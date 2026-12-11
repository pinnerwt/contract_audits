/-
  Evm/Protocols/Bedrock/Global.lean — Formal Verification of Bedrock (`uniBTC` + `Vault`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/bedrock/contracts/contracts/`):
    - `Vault.sol:16-47, 55-102, 167-214, 254-301`, `uniBTC.sol:10-85, 98-111`, `uniBTCRate.sol:8-41`
  Composes raw `stepUser` + `stepAdmin` via `Evm.Runtime.compose2_inductive_invariant` (zero wrappers).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Bedrock

open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive BedrockAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited

def BedrockAccount.toAddr : BedrockAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def ONE_UNIBTC         : Nat := 10 ^ 8   -- `uniBTC.sol:38-40` (`decimals() = 8`, satoshis)
def EXCHANGE_RATE_BASE : Nat := 10 ^ 10  -- `Vault.sol:35` (`1e10`, 18-dec BTC to 8-dec uniBTC)

/-- Canonical `TokenSpec` for 8-decimal wrapped BTC collateral (e.g. WBTC). -/
def specWbtc : TokenSpec :=
  { tokenAddr := addr 0x2260
    flags := { feeBps := 0, isRebasing := false, hasCallbackHook := false,
               hasBlacklist := false, isUpgradeable := false } }

/-- Global Bedrock (`Vault` + `uniBTC`) state. -/
structure BedrockWorld where
  totalUniBtcSupply : Nat                    -- `uniBTC.sol:10, 42-53` (`ERC20Upgradeable._totalSupply`)
  wbtcBacking       : Nat                    -- Vault 8-dec BTC backing (`Vault.sol:276, 99-102`)
  cap               : Nat                    -- `Vault.sol:27, 203-214, 259, 274` (`caps[_token]`)
  paused            : Bool                   -- `Vault.sol:28, 41, 167-198` (`paused` / `outOfService`)
  userUniBtc        : BedrockAccount → Nat   -- `uniBTC.sol:10, 68-73` (`ERC20Upgradeable._balances`)
  frozen            : BedrockAccount → Bool  -- `uniBTC.sol:15, 68-85` (`frozenUsers`)
  btcToken          : TokenSpec              -- Wrapped BTC collateral token risk profile

def sumUserUniBtc (s : BedrockWorld) : Nat :=
  s.userUniBtc .alice + s.userUniBtc .bob + s.userUniBtc .attacker + s.userUniBtc .treasury

def updBal (f : BedrockAccount → Nat) (a : BedrockAccount) (v : Nat) : BedrockAccount → Nat :=
  fun x => if x == a then v else f x

def updFrozen (f : BedrockAccount → Bool) (a : BedrockAccount) (v : Bool) : BedrockAccount → Bool :=
  fun x => if x == a then v else f x

/-- Verbatim 18-decimal BTC -> 8-decimal `uniBTC` scaling & silent dust remainder (`Vault.sol:270, 276, 296-299`). -/
def calcMint18 (amount18 : Nat) : Nat × Nat :=
  (amount18 / EXCHANGE_RATE_BASE, amount18 % EXCHANGE_RATE_BASE)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive UserAction where
  | mintWithWbtc  (caller : BedrockAccount) (amount : Nat)
  | mintWithBtc18 (caller : BedrockAccount) (amount18 : Nat)
  | transfer      (sender recipient : BedrockAccount) (amount : Nat)
  | burn          (caller : BedrockAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive AdminAction where
  | setPaused                (flag : Bool)
  | setCap                   (newCap : Nat)
  | executeCustodialWithdraw (amount : Nat)
  | freezeUser               (target : BedrockAccount) (flag : Bool)
  | mintByMinter             (to : BedrockAccount) (amount : Nat)
  deriving DecidableEq, Repr

def stepUser (s : BedrockWorld) (act : UserAction) : RuntimeResult BedrockWorld :=
  match act with
  | .mintWithWbtc caller amount => -- `Vault.sol:93-96, 269-280, 295` (8-dec 1:1 fixed ratio)
      if s.paused then .error (.Revert "SYS002")
      else if amount == 0 then .error (.Revert "USR010")
      else if s.cap == 0 || s.wbtcBacking + amount > s.cap then .error (.Revert "USR003")
      else
        .ok { s with
          totalUniBtcSupply := s.totalUniBtcSupply + amount
          wbtcBacking       := s.wbtcBacking + amount
          userUniBtc        := updBal s.userUniBtc caller (s.userUniBtc caller + amount) }
  | .mintWithBtc18 caller amount18 => -- `Vault.sol:85-88, 254-264, 270, 276, 285-299` (18-dec / 1e10)
      let uniBtcAmt := amount18 / EXCHANGE_RATE_BASE
      if s.paused then .error (.Revert "SYS002")
      else if uniBtcAmt == 0 then .error (.Revert "USR010")
      else if s.cap == 0 || s.wbtcBacking + uniBtcAmt > s.cap then .error (.Revert "USR003")
      else
        .ok { s with
          totalUniBtcSupply := s.totalUniBtcSupply + uniBtcAmt
          wbtcBacking       := s.wbtcBacking + uniBtcAmt
          userUniBtc        := updBal s.userUniBtc caller (s.userUniBtc caller + uniBtcAmt) }
  | .transfer sender recipient amount => -- `uniBTC.sol:68-73` (`_transfer` + `frozenUsers`)
      if s.frozen sender && recipient != .treasury then .error (.Revert "USR016")
      else if amount > s.userUniBtc sender then .error (.Revert "ERC20InsufficientBalance")
      else
        let afterSub := updBal s.userUniBtc sender (s.userUniBtc sender - amount)
        .ok { s with userUniBtc := updBal afterSub recipient (afterSub recipient + amount) }
  | .burn caller amount => -- `uniBTC.sol:46-48` (`burn(uint256)`)
      if amount > s.userUniBtc caller then .error (.Revert "ERC20InsufficientBalance")
      else
        .ok { s with
          totalUniBtcSupply := s.totalUniBtcSupply - amount
          userUniBtc        := updBal s.userUniBtc caller (s.userUniBtc caller - amount) }

def stepAdmin (s : BedrockWorld) (act : AdminAction) : RuntimeResult BedrockWorld :=
  match act with
  | .setPaused flag => .ok { s with paused := flag } -- `Vault.sol:167-198` (`PAUSER_ROLE`)
  | .setCap newCap => -- `Vault.sol:203-214` (`DEFAULT_ADMIN_ROLE`, only checks `_cap > 0`)
      if newCap == 0 then .error (.Revert "USR017") else .ok { s with cap := newCap }
  | .executeCustodialWithdraw amount => -- `Vault.sol:99-102` (`OPERATOR_ROLE`: `execute`)
      if s.paused then .error (.Revert "SYS011")
      else if amount > s.wbtcBacking then .error (.Revert "InsufficientBacking")
      else .ok { s with wbtcBacking := s.wbtcBacking - amount }
  | .freezeUser target flag => -- `uniBTC.sol:75-85` (`FREEZER_ROLE`)
      .ok { s with frozen := updFrozen s.frozen target flag }
  | .mintByMinter to amount => -- `uniBTC.sol:42-44` (`MINTER_ROLE` direct mint)
      .ok { s with
        totalUniBtcSupply := s.totalUniBtcSupply + amount
        userUniBtc        := updBal s.userUniBtc to (s.userUniBtc to + amount) }

/-! ### Global Invariant & Wrapper-Free Composition -/

def BedrockGlobalInv (s : BedrockWorld) : Prop :=
  sumUserUniBtc s = s.totalUniBtcSupply

def bedrockSystem (init : BedrockWorld → Prop) :
    EvmSystem BedrockWorld (Action2 UserAction AdminAction) :=
  compose2 init stepUser stepAdmin

private theorem sum_upd_add (f : BedrockAccount → Nat) (a : BedrockAccount) (d : Nat) :
    (updBal f a (f a + d) .alice + updBal f a (f a + d) .bob +
     updBal f a (f a + d) .attacker + updBal f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by
  cases a <;> simp [updBal] <;> omega

private theorem sum_upd_sub (f : BedrockAccount → Nat) (a : BedrockAccount) (d : Nat) (h : d ≤ f a) :
    (updBal f a (f a - d) .alice + updBal f a (f a - d) .bob +
     updBal f a (f a - d) .attacker + updBal f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by
  cases a <;> simp [updBal] <;> omega

theorem stepUser_preserves_inv (s : BedrockWorld) (act : UserAction) (s' : BedrockWorld)
    (hInv : BedrockGlobalInv s) (hStep : stepUser s act = .ok s') : BedrockGlobalInv s' := by
  cases act with
  | mintWithWbtc caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userUniBtc caller amount
      simp only [BedrockGlobalInv, sumUserUniBtc] at *; omega
  | mintWithBtc18 caller amount18 =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userUniBtc caller (amount18 / EXCHANGE_RATE_BASE)
      simp only [BedrockGlobalInv, sumUserUniBtc] at *; omega
  | transfer sender recipient amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userUniBtc sender amount (by omega)
      have hAdd := sum_upd_add (updBal s.userUniBtc sender (s.userUniBtc sender - amount)) recipient amount
      simp only [BedrockGlobalInv, sumUserUniBtc] at *; omega
  | burn caller amount =>
      simp only [stepUser] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userUniBtc caller amount (by omega)
      simp only [BedrockGlobalInv, sumUserUniBtc] at *; omega

theorem stepAdmin_preserves_inv (s : BedrockWorld) (act : AdminAction) (s' : BedrockWorld)
    (hInv : BedrockGlobalInv s) (hStep : stepAdmin s act = .ok s') : BedrockGlobalInv s' := by
  cases act with
  | setPaused _ => simp only [stepAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | setCap _ =>
      simp only [stepAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | executeCustodialWithdraw _ =>
      simp only [stepAdmin] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact hInv
  | freezeUser _ _ => simp only [stepAdmin] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | mintByMinter to amount =>
      simp only [stepAdmin] at hStep; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userUniBtc to amount
      simp only [BedrockGlobalInv, sumUserUniBtc] at *; omega

/-- **Inductive uniBTC Supply Conservation Theorem**: `sumUserUniBtc s = s.totalUniBtcSupply`
    across all reachable states of the composed raw User + Admin system. -/
theorem bedrock_supply_conservation_inductive (init : BedrockWorld → Prop)
    (hInit : ∀ s, init s → BedrockGlobalInv s) :
    ∀ s, Reachable (bedrockSystem init) s → BedrockGlobalInv s :=
  compose2_inductive_invariant init BedrockGlobalInv stepUser stepAdmin
    hInit stepUser_preserves_inv stepAdmin_preserves_inv

/-- **Vault Cap Enforcement Theorem** (`Vault.sol:274`): any successful `mintWithWbtc` enforces
    `s'.cap > 0 ∧ s'.wbtcBacking ≤ s'.cap`. -/
theorem bedrock_mint_cap_enforced (s s' : BedrockWorld) (caller : BedrockAccount) (amount : Nat)
    (hStep : stepUser s (.mintWithWbtc caller amount) = .ok s') :
    s'.cap > 0 ∧ s'.wbtcBacking ≤ s'.cap := by
  simp only [stepUser] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hCap, hStep⟩; injection hStep with hEq; subst hEq
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hCap
  dsimp only; omega

/-! ### Machine-Checked Counterexample Theorem (Pause + Custodial Drain + 18-Dec Dust + Freezer Seams) -/

def witnessBedrockState : BedrockWorld := {
  totalUniBtcSupply := 100 * ONE_UNIBTC
  wbtcBacking       := 100 * ONE_UNIBTC
  cap               := 500 * ONE_UNIBTC
  paused            := false
  userUniBtc        := fun a =>
    if a == .alice then 60 * ONE_UNIBTC else if a == .bob then 39 * ONE_UNIBTC
    else if a == .attacker then ONE_UNIBTC else 0
  frozen            := fun _ => false
  btcToken          := specWbtc }

theorem witnessBedrockState_valid : BedrockGlobalInv witnessBedrockState := rfl

/-- **Real Seam / Counterexample Theorem**:
    1. **18-Decimal Dust Truncation Seam** (`Vault.sol:35, 270, 276, 296-299`): `_mint` discards the
       rounded input returned by `_amounts`, pulling full `10^10 + 9999999999` wei of 18-dec BTC while
       minting only `1` satoshi (`9999999999` wei dust lost), and reverting `"USR010"` below `10^10`.
    2. **Vault Pause DoS Seam** (`Vault.sol:28, 41, 94, 167-198`): `PAUSER_ROLE` sets `paused = true`,
       preserving `BedrockGlobalInv` while blocking `mintWithWbtc` (`"SYS002"`).
    3. **Custodial `execute` Drain Seam** (`Vault.sol:30, 99-102`): `OPERATOR_ROLE` withdraws `50 BTC`
       of `wbtcBacking` via `execute` while `totalUniBtcSupply` stays `100 BTC` (breaking 1:1 on-chain
       backing with no direct `Vault.redeem`).
    4. **`FREEZER_ROLE` Transfer Blacklist Seam** (`uniBTC.sol:15, 68-79`): freezing `.alice` preserves
       `BedrockGlobalInv` yet blocks `.alice` -> `.bob` transfers (`"USR016"`). -/
theorem counterexample_bedrock_pause_or_custody_seam :
    BedrockGlobalInv witnessBedrockState ∧
    (calcMint18 (EXCHANGE_RATE_BASE + 9999999999) = (1, 9999999999) ∧
     stepUser witnessBedrockState (.mintWithBtc18 .attacker (EXCHANGE_RATE_BASE - 1)) =
       .error (.Revert "USR010")) ∧
    (∃ sPaused, stepAdmin witnessBedrockState (.setPaused true) = .ok sPaused ∧
      BedrockGlobalInv sPaused ∧
      stepUser sPaused (.mintWithWbtc .alice ONE_UNIBTC) = .error (.Revert "SYS002")) ∧
    (∃ sDrained, stepAdmin witnessBedrockState (.executeCustodialWithdraw (50 * ONE_UNIBTC)) = .ok sDrained ∧
      BedrockGlobalInv sDrained ∧
      sDrained.totalUniBtcSupply > sDrained.wbtcBacking) ∧
    (∃ sFrozen, stepAdmin witnessBedrockState (.freezeUser .alice true) = .ok sFrozen ∧
      BedrockGlobalInv sFrozen ∧
      stepUser sFrozen (.transfer .alice .bob ONE_UNIBTC) = .error (.Revert "USR016")) :=
  ⟨witnessBedrockState_valid,
   ⟨rfl, rfl⟩,
   ⟨{ witnessBedrockState with paused := true }, rfl, rfl, rfl⟩,
   ⟨{ witnessBedrockState with wbtcBacking := 50 * ONE_UNIBTC }, rfl, rfl, by decide⟩,
   ⟨{ witnessBedrockState with frozen := updFrozen witnessBedrockState.frozen .alice true },
    rfl, rfl, rfl⟩⟩

end Evm.Protocols.Bedrock
