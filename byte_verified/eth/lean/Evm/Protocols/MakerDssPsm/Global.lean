/-
  Evm/Protocols/MakerDssPsm/Global.lean — Formal Verification of MakerDAO DSS PSM (`DssPsm` + `AuthGemJoin5`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/dss-psm/`):
    - `src/psm.sol`: `DssPsm` (`L35`), `to18ConversionFactor = 10 ** (18 - gemJoin__.dec())` (`L50, 72`),
      `tin`/`tout` (`L52-53`), `WAD = 10 ** 18` (`L78`), `RAY = 10 ** 27` (`L79`),
      unbounded `file("tin"|"tout", data)` (`L91-97`), `hope`/`nope` (`L101-106`),
      `sellGem(usr, gemAmt)` (`L109-119`), `buyGem(usr, gemAmt)` (`L121-132`).
    - `src/join-5-auth.sol`: `AuthGemJoin5` (`L35`), `require(dec_ < 18)` (`L64`), `cage()` (`L72-75`),
      `join(urn, amt, msgSender)` checking `live == 1` (`L81-88`), `exit(usr, amt)` omitting `live` check (`L90-96`).
    - `src/join-auth.sol`: 18-dec `AuthGemJoin` (`L31-80`); `src/join-8-auth.sol`: `AuthGemJoin8` impl-allowlist (`L38-111`).
  Composes raw `stepUser` + `stepGov` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.MakerDssPsm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive PsmAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited

def WAD       : Nat := 10 ^ 18  -- `src/psm.sol:78`
def RAY       : Nat := 10 ^ 27  -- `src/psm.sol:79`
def USDC_DEC  : Nat := 6        -- USDC 6 decimals (`src/join-5-auth.sol:63-64`)
def USDC_CONV : Nat := 10 ^ 12  -- `10 ** (18 - 6)` (`src/psm.sol:72`)

/-- Global MakerDAO DSS PSM state (`DssPsm` + `AuthGemJoin5` + `Vat` ilk + `Vow` fee sink + USDC blacklist). -/
structure PsmWorld where
  gemSupply            : Nat               -- total gem supply across users & `AuthGemJoin5` escrow
  userGem              : PsmAccount → Nat  -- `gem.balanceOf(u)` in native `gemDec` decimals
  gemEscrow            : Nat               -- `gem.balanceOf(address(gemJoin))` in native `gemDec` decimals
  psmDebt              : Nat               -- `vat.urns(ilk, psm).art` = `ink` (18-dec WAD, `rate = RAY`)
  userDai              : PsmAccount → Nat  -- `dai.balanceOf(u)` minted via PSM (18-dec WAD)
  vowDai               : Nat               -- `vat.dai(vow) / RAY` accrued toll fees (18-dec WAD)
  tin                  : Nat               -- `DssPsm.tin` toll-in [WAD] (`src/psm.sol:52`)
  tout                 : Nat               -- `DssPsm.tout` toll-out [WAD] (`src/psm.sol:53`)
  debtCeiling          : Nat               -- `vat.ilks(ilk).line / RAY` [WAD] (`src/psm.sol:114`)
  gemDec               : Nat               -- `AuthGemJoin5.dec` (`src/join-5-auth.sol:51, 63-64`)
  to18ConversionFactor : Nat               -- `DssPsm.to18ConversionFactor` (`src/psm.sol:50, 72`)
  live                 : Bool              -- `AuthGemJoin5.live == 1` (`src/join-5-auth.sol:52, 72-75`)
  gemEscrowBlacklisted : Bool              -- USDC issuer blacklist on `address(gemJoin)`
  userBlacklisted      : PsmAccount → Bool -- USDC issuer blacklist on user account
  gemToken             : TokenSpec         -- underlying gem metadata (e.g. `specUsdc`)

def sumAcc (f : PsmAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : PsmAccount → Nat) (a : PsmAccount) (v : Nat) : PsmAccount → Nat :=
  fun x => if x == a then v else f x

inductive UserAction where
  | sellGem (caller : PsmAccount) (usr : PsmAccount) (gemAmt : Nat)
  | buyGem  (caller : PsmAccount) (usr : PsmAccount) (gemAmt : Nat)
  deriving DecidableEq, Repr

inductive GovAction where
  | fileTin         (newTin : Nat)
  | fileTout        (newTout : Nat)
  | setDebtCeiling  (newLine : Nat)
  | cage
  | blacklistEscrow (flag : Bool)
  | blacklistUser   (acc : PsmAccount) (flag : Bool)
  deriving DecidableEq, Repr

/-- Subsystem A: raw user actions (`src/psm.sol:109-132`, `src/join-5-auth.sol:81-96`). -/
def stepUser (s : PsmWorld) (act : UserAction) : RuntimeResult PsmWorld :=
  match act with
  | .sellGem caller usr gemAmt =>
      let gemAmt18 := gemAmt * s.to18ConversionFactor                                        -- `src/psm.sol:110`
      let fee      := (gemAmt18 * s.tin) / WAD                                               -- `src/psm.sol:111`
      if fee > gemAmt18 then .error (.Revert "DssPsm/sub-underflow")                         -- `src/psm.sol:112, 83-85`
      else if !s.live then .error (.Revert "AuthGemJoin5/not-live")                          -- `src/join-5-auth.sol:82`
      else if s.gemEscrowBlacklisted || s.userBlacklisted caller then
        .error (.Revert "AuthGemJoin5/failed-transfer")                                      -- `src/join-5-auth.sol:86`
      else if gemAmt > s.userGem caller then .error .InsufficientBalance                     -- `src/join-5-auth.sol:86`
      else if s.psmDebt + gemAmt18 > s.debtCeiling then .error (.Revert "Vat/ceiling-exceeded") -- `src/psm.sol:114`
      else
        let daiAmt := gemAmt18 - fee                                                         -- `src/psm.sol:112`
        let del    := deliveredAmount s.gemToken gemAmt
        .ok { s with userGem   := updAcc s.userGem caller (s.userGem caller - gemAmt),
                     gemEscrow := s.gemEscrow + del,
                     psmDebt   := s.psmDebt + gemAmt18,
                     vowDai    := s.vowDai + fee,
                     userDai   := updAcc s.userDai usr (s.userDai usr + daiAmt) }            -- `src/psm.sol:115-116`
  | .buyGem caller usr gemAmt =>
      -- Note: `AuthGemJoin5.exit` (`src/join-5-auth.sol:90-96`) intentionally omits `require(live == 1)`!
      let gemAmt18 := gemAmt * s.to18ConversionFactor                                        -- `src/psm.sol:122`
      let fee      := (gemAmt18 * s.tout) / WAD                                              -- `src/psm.sol:123`
      let daiAmt   := gemAmt18 + fee                                                         -- `src/psm.sol:124`
      if daiAmt > s.userDai caller then .error (.Revert "DssPsm/failed-transfer")            -- `src/psm.sol:125`
      else if gemAmt18 > s.psmDebt || gemAmt > s.gemEscrow then .error (.Revert "Vat/underflow") -- `src/psm.sol:127`
      else if s.gemEscrowBlacklisted || s.userBlacklisted usr then
        .error (.Revert "AuthGemJoin5/failed-transfer")                                      -- `src/join-5-auth.sol:94`
      else
        let del := deliveredAmount s.gemToken gemAmt
        .ok { s with userDai   := updAcc s.userDai caller (s.userDai caller - daiAmt),
                     psmDebt   := s.psmDebt - gemAmt18,
                     vowDai    := s.vowDai + fee,
                     gemEscrow := s.gemEscrow - gemAmt,
                     userGem   := updAcc s.userGem usr (s.userGem usr + del) }               -- `src/psm.sol:126-129`

/-- Subsystem B: raw governance & USDC issuer actions (`src/psm.sol:91-97`, `src/join-5-auth.sol:72-75`). -/
def stepGov (s : PsmWorld) (act : GovAction) : RuntimeResult PsmWorld :=
  match act with
  | .fileTin newTin          => .ok { s with tin := newTin }                                 -- `src/psm.sol:92` (unbounded!)
  | .fileTout newTout        => .ok { s with tout := newTout }                               -- `src/psm.sol:93` (unbounded!)
  | .setDebtCeiling newLine  => .ok { s with debtCeiling := newLine }                        -- `Vat.file(ilk, "line", ...)`
  | .cage                    => .ok { s with live := false }                                 -- `src/join-5-auth.sol:72-75`
  | .blacklistEscrow flag    => .ok { s with gemEscrowBlacklisted := flag }                  -- USDC issuer blacklist
  | .blacklistUser acc flag  =>
      .ok { s with userBlacklisted := fun x => if x == acc then flag else s.userBlacklisted x }

/-- Global MakerDAO DSS PSM 1:1 gem-to-DAI backing, supply conservation & decimal-scaling invariant. -/
def MakerDssPsmGlobalInv (s : PsmWorld) : Prop :=
  s.psmDebt = s.gemEscrow * s.to18ConversionFactor ∧
  sumAcc s.userDai + s.vowDai = s.psmDebt ∧
  s.gemSupply = sumAcc s.userGem + s.gemEscrow ∧
  s.to18ConversionFactor = 10 ^ (18 - s.gemDec) ∧ s.gemDec < 18 ∧
  s.gemToken.flags.feeBps = 0 ∧ s.gemToken.flags.isRebasing = false

private theorem sumAcc_updAcc (f : PsmAccount → Nat) (a : PsmAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by
  cases a <;> simp [sumAcc, updAcc] <;> omega

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepUser_preserves_inv (s : PsmWorld) (act : UserAction) (s' : PsmWorld)
    (hInv : MakerDssPsmGlobalInv s) (hStep : stepUser s act = .ok s') : MakerDssPsmGlobalInv s' := by
  rcases hInv with ⟨hBack, hDai, hGem, hConv, hDec, hFee, hReb⟩
  cases act with
  | sellGem caller usr gemAmt =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hFeeLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hGemLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hDel : deliveredAmount s.gemToken gemAmt = gemAmt := by simp [deliveredAmount, hFee, hReb]
      have hUG := sumAcc_updAcc s.userGem caller (s.userGem caller - gemAmt)
      have hUD := sumAcc_updAcc s.userDai usr (s.userDai usr + (gemAmt * s.to18ConversionFactor - (gemAmt * s.to18ConversionFactor * s.tin) / WAD))
      have hMul : (s.gemEscrow + gemAmt) * s.to18ConversionFactor =
                  s.gemEscrow * s.to18ConversionFactor + gemAmt * s.to18ConversionFactor := Nat.add_mul _ _ _
      exact ⟨by simp [hDel]; omega, by dsimp only; omega, by simp [hDel]; omega, hConv, hDec, hFee, hReb⟩
  | buyGem caller usr gemAmt =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hDaiLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hDebtLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hDel : deliveredAmount s.gemToken gemAmt = gemAmt := by simp [deliveredAmount, hFee, hReb]
      have hUG := sumAcc_updAcc s.userGem usr (s.userGem usr + gemAmt)
      have hUD := sumAcc_updAcc s.userDai caller (s.userDai caller - (gemAmt * s.to18ConversionFactor + (gemAmt * s.to18ConversionFactor * s.tout) / WAD))
      have hMul : (s.gemEscrow - gemAmt) * s.to18ConversionFactor =
                  s.gemEscrow * s.to18ConversionFactor - gemAmt * s.to18ConversionFactor := Nat.sub_mul _ _ _
      have hDebtOk : ¬ gemAmt * s.to18ConversionFactor > s.psmDebt := by
        intro h; exact hDebtLe (by simp [h])
      have hEscOk : ¬ gemAmt > s.gemEscrow := by
        intro h; exact hDebtLe (by simp [h])
      exact ⟨by dsimp only; omega, by dsimp only; omega, by simp [hDel]; omega, hConv, hDec, hFee, hReb⟩

theorem stepGov_preserves_inv (s : PsmWorld) (act : GovAction) (s' : PsmWorld)
    (hInv : MakerDssPsmGlobalInv s) (hStep : stepGov s act = .ok s') : MakerDssPsmGlobalInv s' := by
  rcases hInv with ⟨hBack, hDai, hGem, hConv, hDec, hFee, hReb⟩
  cases act <;> simp only [stepGov] at hStep <;> injection hStep with hEq <;> subst hEq <;>
    exact ⟨hBack, hDai, hGem, hConv, hDec, hFee, hReb⟩

def makerDssPsmSystem (init : PsmWorld → Prop) : EvmSystem PsmWorld (Action2 UserAction GovAction) :=
  compose2 init stepUser stepGov

/-- **Theorem 1 (1:1 Gem-to-DAI Backing & Supply Conservation — Inductive)**:
    Composed raw `stepUser` + `stepGov` preserves `MakerDssPsmGlobalInv` across all reachable states:
    `psmDebt = gemEscrow * 10^(18 - gemDec)` and `sumAcc userDai + vowDai = psmDebt`. -/
theorem maker_dss_psm_solvency_inductive (init : PsmWorld → Prop) (hInit : ∀ s, init s → MakerDssPsmGlobalInv s) :
    ∀ s, Reachable (makerDssPsmSystem init) s → MakerDssPsmGlobalInv s :=
  compose2_inductive_invariant init MakerDssPsmGlobalInv stepUser stepGov hInit
    stepUser_preserves_inv stepGov_preserves_inv

/-- **Theorem 2 (`sellGem` Debt Ceiling Enforcement)**:
    Any successful `sellGem` (`src/psm.sol:114`) strictly respects `psmDebt ≤ debtCeiling`. -/
theorem sellGem_enforces_debt_ceiling (s s' : PsmWorld) (caller usr : PsmAccount) (gemAmt : Nat)
    (hStep : stepUser s (.sellGem caller usr gemAmt) = .ok s') :
    s'.psmDebt ≤ s'.debtCeiling := by
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hCeil, hStep⟩
  injection hStep with hEq; subst hEq
  dsimp only; omega

def witnessUsdcPsm : PsmWorld :=
  { gemSupply            := 2000 * 10 ^ 6,
    userGem              := fun u => match u with | .alice => 1000 * 10 ^ 6 | .bob => 1000 * 10 ^ 6 | .attacker => 0,
    gemEscrow            := 0,
    psmDebt              := 0,
    userDai              := fun _ => 0,
    vowDai               := 0,
    tin                  := 0,
    tout                 := 0,
    debtCeiling          := 1000 * 10 ^ 18,
    gemDec               := USDC_DEC,
    to18ConversionFactor := USDC_CONV,
    live                 := true,
    gemEscrowBlacklisted := false,
    userBlacklisted      := fun _ => false,
    gemToken             := Evm.Protocols.TokenRisk.specUsdc }

/-- **Theorem 3 (Counterexample — USDC Blacklist Escrow Freeze, Debt-Ceiling Saturation, Unbounded `tin` & `cage`)**:
    Starting from valid `witnessUsdcPsm` (`debtCeiling = 1000 DAI`, `tin = tout = 0`):
    1. Alice calls `sellGem(1000 USDC)` -> `psmDebt = 1000e18 = debtCeiling`, `gemEscrow = 1000e6`.
    2. Bob's `sellGem(1 USDC)` reverts `"Vat/ceiling-exceeded"` (line saturated; downward peg arb halted).
    3. USDC issuer blacklists `AuthGemJoin5` escrow (`blacklistEscrow true`): Alice's `buyGem(1000 USDC)` reverts
       `"AuthGemJoin5/failed-transfer"` (`src/join-5-auth.sol:94`), freezing 1,000 DAI holders' exit!
    4. Governance calls unbounded `fileTin(2 * WAD)` (`src/psm.sol:92`): `sellGem` underflows `sub(gemAmt18, fee)`
       and reverts `"DssPsm/sub-underflow"` (`src/psm.sol:112`).
    5. Governance calls `cage()` (`src/join-5-auth.sol:72-75`): `sellGem` reverts `"AuthGemJoin5/not-live"` (`L82`),
       while `buyGem` remains unblocked once not blacklisted (`L90-96`). -/
theorem counterexample_dss_psm_usdc_blacklist_and_fee_ceiling_seam :
    ∃ s1 sBlk sTin sCaged,
      MakerDssPsmGlobalInv witnessUsdcPsm ∧
      stepUser witnessUsdcPsm (.sellGem .alice .alice (1000 * 10 ^ 6)) = .ok s1 ∧
      s1.psmDebt = 1000 * 10 ^ 18 ∧ s1.gemEscrow = 1000 * 10 ^ 6 ∧
      stepUser s1 (.sellGem .bob .bob (10 ^ 6)) = .error (.Revert "Vat/ceiling-exceeded") ∧
      stepGov s1 (.blacklistEscrow true) = .ok sBlk ∧
      stepUser sBlk (.buyGem .alice .alice (1000 * 10 ^ 6)) = .error (.Revert "AuthGemJoin5/failed-transfer") ∧
      stepGov s1 (.fileTin (2 * WAD)) = .ok sTin ∧
      stepUser sTin (.sellGem .bob .bob (10 ^ 6)) = .error (.Revert "DssPsm/sub-underflow") ∧
      stepGov s1 .cage = .ok sCaged ∧
      stepUser sCaged (.sellGem .bob .bob (10 ^ 6)) = .error (.Revert "AuthGemJoin5/not-live") := by
  let s1 : PsmWorld :=
    { witnessUsdcPsm with
        userGem   := updAcc witnessUsdcPsm.userGem .alice 0,
        gemEscrow := 1000 * 10 ^ 6,
        psmDebt   := 1000 * 10 ^ 18,
        userDai   := updAcc witnessUsdcPsm.userDai .alice (1000 * 10 ^ 18) }
  let sBlk   : PsmWorld := { s1 with gemEscrowBlacklisted := true }
  let sTin   : PsmWorld := { s1 with tin := 2 * WAD }
  let sCaged : PsmWorld := { s1 with live := false }
  have hMul : 1000 * 10 ^ 6 * USDC_CONV = 1000 * 10 ^ 18 := by rw [USDC_CONV, Nat.mul_assoc, ← Nat.pow_add]
  have hPos : 10 ^ 6 * USDC_CONV > 0 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨s1, sBlk, sTin, sCaged, ?_, ?_, rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
  · exact ⟨by simp [witnessUsdcPsm], by simp [witnessUsdcPsm, sumAcc], by simp [witnessUsdcPsm, sumAcc],
           by simp [witnessUsdcPsm, USDC_DEC, USDC_CONV], by simp [witnessUsdcPsm, USDC_DEC], rfl, rfl⟩
  · simp [stepUser, deliveredAmount, witnessUsdcPsm, s1, hMul, Evm.Protocols.TokenRisk.specUsdc]
  · simp [stepUser, s1, witnessUsdcPsm, updAcc]; omega
  · simp [stepUser, sBlk, s1, witnessUsdcPsm, updAcc, hMul]
  · have hWadPos : WAD > 0 := Nat.pow_pos (by decide)
    have hFee : (10 ^ 6 * USDC_CONV * (2 * WAD)) / WAD = 10 ^ 6 * USDC_CONV * 2 := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hWadPos]
    have hGt : 10 ^ 6 * USDC_CONV * 2 > 10 ^ 6 * USDC_CONV := by omega
    simp [stepUser, sTin, s1, witnessUsdcPsm, hFee, hGt]
  · simp [stepUser, sCaged, s1, witnessUsdcPsm]

end Evm.Protocols.MakerDssPsm
