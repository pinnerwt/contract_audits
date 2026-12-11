/-
  Evm/Protocols/ThresholdTbtc/Global.lean — Formal Verification of Threshold Network (`tBTC` v2)
  Sources (`/home/pgi/trading/audits/evm-next45/tbtc/solidity/contracts/`):
    - `vault/TBTCVault.sol` (85-171, 214-240, 310-372), `vault/TBTCOptimisticMinting.sol` (47-76, 177-180, 237-365, 453-564)
    - `bank/Bank.sol` (35, 94-109, 208-224, 320-362), `bridge/Bridge.sol` (314-322, 528-535, 554, 568-660), `token/TBTC.sol` (8-10)
  Composes `stepMintUnmint` + `stepGuardian` via `Evm.Runtime.compose2_inductive_invariant` (zero wrapper guards).
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ThresholdTbtc
open Evm.Vm Evm.Runtime

inductive TbtcAccount where | alice | bob | attacker | treasury deriving DecidableEq, Repr, Inhabited
def TbtcAccount.toAddr : TbtcAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .attacker => addr 0xBAD | .treasury => addr 0x7BEA

def SATOSHI_MULTIPLIER         : Nat := 10 ^ 10  -- `TBTCOptimisticMinting.sol:50`
def ONE_BTC_WEI                : Nat := 10 ^ 18  -- 1 tBTC (18 decimals, `TBTC.sol:8-9`)
def DEFAULT_OPT_MINT_DELAY     : Nat := 10800    -- 3 hours (`TBTCOptimisticMinting.sol:76`)
def DEFAULT_REDEMPTION_FEE_DIV : Nat := 2000     -- 0.05% = 1/2000 (`Bridge.sol:319`)

/-- Global `tBTC` v2 (`TBTCVault` + `Bank` + `Bridge`) state (Bank balances scaled by `SATOSHI_MULTIPLIER`). -/
structure TbtcWorld where
  bankVaultBalance     : Nat                 -- `Bank.balanceOf(TBTCVault) * SATOSHI_MULTIPLIER`
  tbtcTotalSupply      : Nat                 -- `TBTC.totalSupply()`
  optimisticMintDelay  : Nat                 -- `TBTCOptimisticMinting.sol:76` (`3 hours`)
  optimisticMintPaused : Bool                -- `TBTCOptimisticMinting.sol:58`
  unmintFeeDivisor     : Nat                 -- `Bridge.sol:319` (`redemptionTreasuryFeeDivisor`)
  userTbtc             : TbtcAccount → Nat   -- `TBTC.balanceOf`
  userBankBal          : TbtcAccount → Nat   -- `Bank.balanceOf(user) * SATOSHI_MULTIPLIER`

def sumUserTbtc (s : TbtcWorld) : Nat :=
  s.userTbtc .alice + s.userTbtc .bob + s.userTbtc .attacker + s.userTbtc .treasury

def updBal (f : TbtcAccount → Nat) (a : TbtcAccount) (v : Nat) : TbtcAccount → Nat :=
  fun x => if x == a then v else f x

/-- Verbatim `TBTCVault.amountToSatoshis` (`TBTCVault.sol:310-322`). -/
def amountToSatoshis (amount : Nat) : Nat × Nat × Nat :=
  let remainder := amount % SATOSHI_MULTIPLIER
  let convertible := amount - remainder
  (convertible, remainder, convertible / SATOSHI_MULTIPLIER)

/-- Verbatim treasury fee rounding (`Bridge.sol:554, 596`, `TBTCOptimisticMinting.sol:338-340`). -/
def feeWei (satoshis divisor : Nat) : Nat :=
  if divisor > 0 then (satoshis / divisor) * SATOSHI_MULTIPLIER else 0

/-! ### Raw Subsystems (Zero Wrapper Guards) -/

inductive MintUnmintAction where
  | mint                   (caller : TbtcAccount) (amount : Nat)
  | unmint                 (caller : TbtcAccount) (amount : Nat)
  | optimisticMintFinalize (caller : TbtcAccount) (requestedAt nowTs amount : Nat)
  | transfer               (sender recipient : TbtcAccount) (amount : Nat)
  | bridgeSweepDonation    (amount : Nat)
  deriving DecidableEq, Repr

inductive GuardianAction where
  | pauseOptimisticMinting
  | unpauseOptimisticMinting
  | setOptimisticMintDelay (newDelay : Nat)
  | setUnmintFeeDivisor    (newDivisor : Nat)
  deriving DecidableEq, Repr

def stepMintUnmint (s : TbtcWorld) (act : MintUnmintAction) : RuntimeResult TbtcWorld :=
  match act with
  | .mint caller amount => -- `TBTCVault.sol:85-96`
      let (convertible, _, _) := amountToSatoshis amount
      if convertible > s.userBankBal caller then .error (.Revert "Amount exceeds balance in the bank")
      else
        .ok { s with
          bankVaultBalance := s.bankVaultBalance + convertible
          tbtcTotalSupply  := s.tbtcTotalSupply + convertible
          userTbtc         := updBal s.userTbtc caller (s.userTbtc caller + convertible)
          userBankBal      := updBal s.userBankBal caller (s.userBankBal caller - convertible) }
  | .unmint caller amount => -- `TBTCVault.sol:148-152, 331-335` + `Bridge.sol:554, 596`
      let (convertible, _, satoshis) := amountToSatoshis amount
      if convertible > s.userTbtc caller then .error (.Revert "ERC20InsufficientBalance")
      else
        let fee := feeWei satoshis s.unmintFeeDivisor
        let afterUser := updBal s.userBankBal caller (s.userBankBal caller + (convertible - fee))
        .ok { s with
          bankVaultBalance := s.bankVaultBalance - convertible
          tbtcTotalSupply  := s.tbtcTotalSupply - convertible
          userTbtc         := updBal s.userTbtc caller (s.userTbtc caller - convertible)
          userBankBal      := updBal afterUser .treasury (afterUser .treasury + fee) }
  | .optimisticMintFinalize caller requestedAt nowTs amount => -- `TBTCOptimisticMinting.sol:288-365`
      if s.optimisticMintPaused then .error (.Revert "Optimistic minting paused")
      else if nowTs ≤ requestedAt + s.optimisticMintDelay then
        .error (.Revert "Optimistic minting delay has not passed yet")
      else
        let (convertible, _, satoshis) := amountToSatoshis amount
        let optFee := feeWei satoshis s.unmintFeeDivisor
        let afterUser := updBal s.userTbtc caller (s.userTbtc caller + (convertible - optFee))
        .ok { s with
          bankVaultBalance := s.bankVaultBalance + convertible
          tbtcTotalSupply  := s.tbtcTotalSupply + convertible
          userTbtc         := updBal afterUser .treasury (afterUser .treasury + optFee) }
  | .transfer sender recipient amount => -- `TBTC.sol:8-9` (`ERC20WithPermit`)
      if amount > s.userTbtc sender then .error (.Revert "ERC20InsufficientBalance")
      else
        let afterSub := updBal s.userTbtc sender (s.userTbtc sender - amount)
        .ok { s with userTbtc := updBal afterSub recipient (afterSub recipient + amount) }
  | .bridgeSweepDonation amount => -- `Bank.sol:320-325` (`increaseBalance` to vault)
      .ok { s with bankVaultBalance := s.bankVaultBalance + amount }

def stepGuardian (s : TbtcWorld) (act : GuardianAction) : RuntimeResult TbtcWorld :=
  match act with
  | .pauseOptimisticMinting => -- `TBTCOptimisticMinting.sol:453-460`
      if s.optimisticMintPaused then .error (.Revert "Optimistic minting already paused")
      else .ok { s with optimisticMintPaused := true }
  | .unpauseOptimisticMinting => -- `TBTCOptimisticMinting.sol:463-467`
      if !s.optimisticMintPaused then .error (.Revert "Optimistic minting is not paused")
      else .ok { s with optimisticMintPaused := false }
  | .setOptimisticMintDelay newDelay => .ok { s with optimisticMintDelay := newDelay } -- `TBTCOptimisticMinting.sol:499-519`
  | .setUnmintFeeDivisor newDivisor  => .ok { s with unmintFeeDivisor := newDivisor } -- `Bridge.sol:198`

/-! ### Global Invariant & Wrapper-Free Composition -/

def TbtcGlobalInv (s : TbtcWorld) : Prop :=
  s.bankVaultBalance ≥ s.tbtcTotalSupply ∧ sumUserTbtc s = s.tbtcTotalSupply

def tbtcSystem (init : TbtcWorld → Prop) :
    EvmSystem TbtcWorld (Action2 MintUnmintAction GuardianAction) :=
  compose2 init stepMintUnmint stepGuardian

private theorem sum_upd_add (f : TbtcAccount → Nat) (a : TbtcAccount) (d : Nat) :
    (updBal f a (f a + d) .alice + updBal f a (f a + d) .bob +
     updBal f a (f a + d) .attacker + updBal f a (f a + d) .treasury) =
    (f .alice + f .bob + f .attacker + f .treasury) + d := by
  cases a <;> simp [updBal] <;> omega

private theorem sum_upd_sub (f : TbtcAccount → Nat) (a : TbtcAccount) (d : Nat) (h : d ≤ f a) :
    (updBal f a (f a - d) .alice + updBal f a (f a - d) .bob +
     updBal f a (f a - d) .attacker + updBal f a (f a - d) .treasury) + d =
    (f .alice + f .bob + f .attacker + f .treasury) := by
  cases a <;> simp [updBal] <;> omega

private theorem user_le_sum (s : TbtcWorld) (a : TbtcAccount) : s.userTbtc a ≤ sumUserTbtc s := by
  cases a <;> simp [sumUserTbtc] <;> omega

private theorem feeWei_le_convertible (amount divisor : Nat) :
    feeWei ((amount - amount % SATOSHI_MULTIPLIER) / SATOSHI_MULTIPLIER) divisor ≤
    amount - amount % SATOSHI_MULTIPLIER := by
  unfold feeWei; split
  · exact Nat.le_trans (Nat.mul_le_mul_right SATOSHI_MULTIPLIER (Nat.div_le_self _ _)) (Nat.div_mul_le_self _ _)
  · exact Nat.zero_le _

theorem stepMintUnmint_preserves_inv (s : TbtcWorld) (act : MintUnmintAction) (s' : TbtcWorld)
    (hInv : TbtcGlobalInv s) (hStep : stepMintUnmint s act = .ok s') : TbtcGlobalInv s' := by
  rcases hInv with ⟨hBack, hSum⟩
  cases act with
  | mint caller amount =>
      simp only [stepMintUnmint, amountToSatoshis] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.userTbtc caller (amount - amount % SATOSHI_MULTIPLIER)
      simp only [TbtcGlobalInv, sumUserTbtc] at *; omega
  | unmint caller amount =>
      simp only [stepMintUnmint, amountToSatoshis] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hLeSum := user_le_sum s caller
      have hSub := sum_upd_sub s.userTbtc caller (amount - amount % SATOSHI_MULTIPLIER) (by omega)
      simp only [TbtcGlobalInv, sumUserTbtc] at *; omega
  | optimisticMintFinalize caller requestedAt nowTs amount =>
      simp only [stepMintUnmint, amountToSatoshis] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hFeeLe := feeWei_le_convertible amount s.unmintFeeDivisor
      have h1 := sum_upd_add s.userTbtc caller
        (amount - amount % SATOSHI_MULTIPLIER -
          feeWei ((amount - amount % SATOSHI_MULTIPLIER) / SATOSHI_MULTIPLIER) s.unmintFeeDivisor)
      have h2 := sum_upd_add
        (updBal s.userTbtc caller (s.userTbtc caller +
          (amount - amount % SATOSHI_MULTIPLIER -
            feeWei ((amount - amount % SATOSHI_MULTIPLIER) / SATOSHI_MULTIPLIER) s.unmintFeeDivisor)))
        .treasury (feeWei ((amount - amount % SATOSHI_MULTIPLIER) / SATOSHI_MULTIPLIER) s.unmintFeeDivisor)
      simp only [TbtcGlobalInv, sumUserTbtc] at *; omega
  | transfer sender recipient amount =>
      simp only [stepMintUnmint] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; injection hStep with hEq; subst hEq
      have hSub := sum_upd_sub s.userTbtc sender amount (by omega)
      have hAdd := sum_upd_add (updBal s.userTbtc sender (s.userTbtc sender - amount)) recipient amount
      simp only [TbtcGlobalInv, sumUserTbtc] at *; omega
  | bridgeSweepDonation amount =>
      simp only [stepMintUnmint] at hStep; injection hStep with hEq; subst hEq
      simp only [TbtcGlobalInv, sumUserTbtc] at *; exact ⟨by omega, hSum⟩

theorem stepGuardian_preserves_inv (s : TbtcWorld) (act : GuardianAction) (s' : TbtcWorld)
    (hInv : TbtcGlobalInv s) (hStep : stepGuardian s act = .ok s') : TbtcGlobalInv s' := by
  cases act with
  | pauseOptimisticMinting =>
      simp only [stepGuardian] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | unpauseOptimisticMinting =>
      simp only [stepGuardian] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact hInv
  | setOptimisticMintDelay _ => simp only [stepGuardian] at hStep; injection hStep with hEq; subst hEq; exact hInv
  | setUnmintFeeDivisor _    => simp only [stepGuardian] at hStep; injection hStep with hEq; subst hEq; exact hInv

/-- **Inductive Bank-Backed tBTC Supply Conservation Theorem**:
    `bankVaultBalance ≥ tbtcTotalSupply ∧ sumUserTbtc = tbtcTotalSupply` across all reachable states. -/
theorem tbtc_bank_backing_inductive (init : TbtcWorld → Prop)
    (hInit : ∀ s, init s → TbtcGlobalInv s) :
    ∀ s, Reachable (tbtcSystem init) s → TbtcGlobalInv s :=
  compose2_inductive_invariant init TbtcGlobalInv stepMintUnmint stepGuardian
    hInit stepMintUnmint_preserves_inv stepGuardian_preserves_inv

/-! ### Machine-Checked Counterexample Theorem (Guardian Pause + Delay + Unmint Fee Rounding) -/

def witnessTbtcState : TbtcWorld := {
  bankVaultBalance     := 100 * ONE_BTC_WEI, tbtcTotalSupply := 100 * ONE_BTC_WEI
  optimisticMintDelay  := DEFAULT_OPT_MINT_DELAY, optimisticMintPaused := false
  unmintFeeDivisor     := DEFAULT_REDEMPTION_FEE_DIV
  userTbtc             := fun a =>
    if a == .alice then 60 * ONE_BTC_WEI else if a == .bob then 39 * ONE_BTC_WEI
    else if a == .attacker then ONE_BTC_WEI else 0
  userBankBal          := fun a => if a == .alice then 5 * ONE_BTC_WEI else 0 }

theorem witnessTbtcState_valid : TbtcGlobalInv witnessTbtcState := ⟨by decide, rfl⟩

/-- **Real Seam / Counterexample Theorem**:
    1. **Optimistic Minting Delay Seam** (`TBTCOptimisticMinting.sol:76, 309-313`): strict `>`
       reverts at `nowTs = requestedAt + optimisticMintDelay` even while unpaused.
    2. **Guardian/Owner Pause Seam** (`TBTCOptimisticMinting.sol:58, 177-180, 453-460`):
       `pauseOptimisticMinting` preserves `TbtcGlobalInv` yet blocks `optimisticMintFinalize`.
    3. **Sub-Satoshi Truncation & Unmint Fee Rounding Seam** (`TBTCVault.sol:310-322`,
       `Bridge.sol:319, 554, 596`): `SATOSHI_MULTIPLIER - 1` truncates to `0`, and `1999` satoshis
       with `unmintFeeDivisor = 2000` rounds treasury fee down to `0`. -/
theorem counterexample_tbtc_guardian_pause_and_delay_seam :
    TbtcGlobalInv witnessTbtcState ∧
    stepMintUnmint witnessTbtcState
      (.optimisticMintFinalize .alice 1000 (1000 + DEFAULT_OPT_MINT_DELAY) ONE_BTC_WEI) =
      .error (.Revert "Optimistic minting delay has not passed yet") ∧
    (∃ sPaused, stepGuardian witnessTbtcState .pauseOptimisticMinting = .ok sPaused ∧
      TbtcGlobalInv sPaused ∧
      stepMintUnmint sPaused
        (.optimisticMintFinalize .alice 1000 (1000 + DEFAULT_OPT_MINT_DELAY + 1) ONE_BTC_WEI) =
        .error (.Revert "Optimistic minting paused")) ∧
    (∃ sDust, stepMintUnmint witnessTbtcState (.unmint .attacker (SATOSHI_MULTIPLIER - 1)) = .ok sDust ∧
      TbtcGlobalInv sDust ∧ sDust.tbtcTotalSupply = witnessTbtcState.tbtcTotalSupply ∧
      sDust.userBankBal .attacker = witnessTbtcState.userBankBal .attacker) ∧
    (∃ sRound, stepMintUnmint witnessTbtcState (.unmint .attacker (1999 * SATOSHI_MULTIPLIER)) = .ok sRound ∧
      TbtcGlobalInv sRound ∧
      sRound.userBankBal .treasury = witnessTbtcState.userBankBal .treasury ∧
      sRound.userBankBal .attacker = witnessTbtcState.userBankBal .attacker + 1999 * SATOSHI_MULTIPLIER) :=
  ⟨witnessTbtcState_valid, rfl,
   ⟨{ witnessTbtcState with optimisticMintPaused := true }, rfl, ⟨by decide, rfl⟩, rfl⟩,
   ⟨_, rfl, ⟨by decide, rfl⟩, rfl, rfl⟩,
   ⟨_, rfl, ⟨by decide, rfl⟩, rfl, rfl⟩⟩

end Evm.Protocols.ThresholdTbtc
