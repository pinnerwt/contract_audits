/-
  Evm/Protocols/CapProtocol/Global.lean — Formal Verification of Cap Protocol (`cUSD`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/cap/contracts/`):
    `token/CapToken.sol` (10-39), `vault/Vault.sol` (35-160), `vault/libraries/VaultLogic.sol` (116-243, 273-323),
    `vault/Minter.sol` (23-130), `vault/libraries/MinterLogic.sol` (25-150),
    `lendingPool/Lender.sol` (55-107), `lendingPool/libraries/BorrowLogic.sol` (61-175),
    `lendingPool/libraries/LiquidationLogic.sol` (68-106), `delegation/Delegation.sol` (39-52, 86-87, 177-214).
  Composes raw subsystems (`stepMintRedeem` + `stepAgentSlash`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.CapProtocol
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

inductive CapAccount where | alice | bob | insuranceFund | agent deriving DecidableEq, Repr, Inhabited

def CapAccount.toAddr : CapAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .insuranceFund => addr 0x1950 | .agent => addr 0xA6E9

/-- Global Cap Protocol state (`CapToken`/`Vault` + `Lender` + `Delegation`). -/
structure CapWorld where
  cUsdTotalSupply    : Nat               -- `CapToken.sol:10`, `Vault.sol:56-57, 69, 96`
  vaultCollateralBal : Nat               -- `VaultLogic.sol:273-275` (`availableBalance = totalSupplies - totalBorrows`)
  agentBorrowed      : Nat               -- `VaultLogic.sol:193, 206` (`totalBorrows`)
  restakedCoverage   : Nat               -- `Delegation.sol:177-196, 209-214` (`coverage` / `slashableCollateral`)
  paused             : Bool              -- `Vault.sol:37, 63, 90, 120, 128, 153-160`
  userCUsd           : CapAccount → Nat  -- `CapToken.sol:10` (`ERC20PermitUpgradeable` balances)
  asset              : TokenSpec         -- Backing collateral ERC-20 (e.g., `specUsdc`)

def updBal (f : CapAccount → Nat) (a : CapAccount) (v : Nat) : CapAccount → Nat := fun x => if x == a then v else f x
def sumCUsd (bal : CapAccount → Nat) : Nat := bal .alice + bal .bob + bal .insuranceFund + bal .agent

inductive MintRedeemAction where
  | mint (receiver : CapAccount) (amountIn fee : Nat)
  | burn (caller : CapAccount) (amountIn fee : Nat)
  | transfer (sender recipient : CapAccount) (amount : Nat)
  | setPaused (p : Bool)
  deriving DecidableEq, Repr

inductive AgentSlashAction where
  | borrow (amount : Nat) | repay (amount : Nat) | liquidateAndSlash (amount : Nat) | updateCoverage (newCoverage : Nat)
  deriving DecidableEq, Repr

/-- Raw Vault mint/burn/transfer/pause (`Vault.sol:35-160`, `VaultLogic.sol:116-180, 232-243, 311-316`). -/
def stepMintRedeem (s : CapWorld) (act : MintRedeemAction) : RuntimeResult CapWorld :=
  match act with
  | .mint receiver amountIn fee => -- `Vault.sol:35-58`, `VaultLogic.sol:116-132`, `MinterLogic.sol:147-148`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amountIn == 0 || fee ≥ amountIn then .error (.Revert "InvalidAmount")
      else
        let amountOut := amountIn - fee
        let delivered := amountIn - (amountIn * s.asset.flags.feeBps) / 10000
        let b1 := updBal s.userCUsd receiver (s.userCUsd receiver + amountOut)
        let b2 := if fee > 0 then updBal b1 .insuranceFund (b1 .insuranceFund + fee) else b1
        .ok { s with cUsdTotalSupply := s.cUsdTotalSupply + amountIn
                     vaultCollateralBal := s.vaultCollateralBal + delivered, userCUsd := b2 }
  | .burn caller amountIn fee => -- `Vault.sol:61-85`, `VaultLogic.sol:138-156, 311-316`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amountIn == 0 || fee ≥ amountIn then .error (.Revert "InvalidAmount")
      else if s.userCUsd caller < amountIn then .error .InsufficientBalance
      else if s.vaultCollateralBal < amountIn then .error (.Revert "InsufficientReserves")
      else .ok { s with cUsdTotalSupply := s.cUsdTotalSupply - amountIn
                        vaultCollateralBal := s.vaultCollateralBal - amountIn
                        userCUsd := updBal s.userCUsd caller (s.userCUsd caller - amountIn) }
  | .transfer sender recipient amount => -- `CapToken.sol:10` (`ERC20PermitUpgradeable`)
      if s.userCUsd sender < amount then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else let b1 := updBal s.userCUsd sender (s.userCUsd sender - amount)
           .ok { s with userCUsd := updBal b1 recipient (b1 recipient + amount) }
  | .setPaused p => .ok { s with paused := p } -- `Vault.sol:153-160`, `VaultLogic.sol:232-243`

/-- Raw Agent borrow/repay/liquidation-slash (`Lender.sol:55-107`, `BorrowLogic.sol:61-175`,
    `LiquidationLogic.sol:68-106`, `Delegation.sol:39-52`). -/
def stepAgentSlash (s : CapWorld) (act : AgentSlashAction) : RuntimeResult CapWorld :=
  match act with
  | .borrow amount => -- `BorrowLogic.sol:61-90`, `VaultLogic.sol:186-197`, `Delegation.sol:177-196`
      if s.paused then .error (.Revert "EnforcedPause")
      else if amount == 0 then .error (.Revert "InvalidAmount")
      else if s.vaultCollateralBal < amount then .error (.Revert "InsufficientReserves")
      else if s.agentBorrowed + amount > s.restakedCoverage then .error (.Revert "ExceedsCoverage")
      else .ok { s with vaultCollateralBal := s.vaultCollateralBal - amount, agentBorrowed := s.agentBorrowed + amount }
  | .repay amount => -- `BorrowLogic.sol:99-175`, `VaultLogic.sol:202-210`
      if s.paused then .error (.Revert "EnforcedPause")
      else let repaid := Nat.min amount s.agentBorrowed
           if repaid == 0 then .error (.Revert "InvalidAmount")
           else .ok { s with agentBorrowed := s.agentBorrowed - repaid, vaultCollateralBal := s.vaultCollateralBal + repaid }
  | .liquidateAndSlash amount => -- `LiquidationLogic.sol:68-106`, `Delegation.sol:39-52`
      if s.paused then .error (.Revert "EnforcedPause")
      else if s.agentBorrowed == 0 then .error (.Revert "NoDebt")
      else if s.restakedCoverage == 0 then .error (.Revert "NoSlashableCollateral")
      else let slashAmt := Nat.min (Nat.min amount s.agentBorrowed) s.restakedCoverage
           if slashAmt == 0 then .error (.Revert "InsufficientLiquidationValue")
           else .ok { s with agentBorrowed := s.agentBorrowed - slashAmt
                             vaultCollateralBal := s.vaultCollateralBal + slashAmt
                             restakedCoverage := s.restakedCoverage - slashAmt }
  | .updateCoverage newCoverage => .ok { s with restakedCoverage := newCoverage } -- `Delegation.sol:142-145, 177-214`

/-- **Cap Global Solvency & Supply Conservation Invariant**:
    1. Exact cUSD supply conservation across all accounts.
    2. cUSD Vault Backing Conservation: `cUsdTotalSupply ≤ vaultCollateralBal + agentBorrowed`.
    3. Backing collateral asset has zero transfer fee (`asset.flags.feeBps = 0`). -/
def CapGlobalInv (s : CapWorld) : Prop :=
  sumCUsd s.userCUsd = s.cUsdTotalSupply ∧
  s.cUsdTotalSupply ≤ s.vaultCollateralBal + s.agentBorrowed ∧
  s.asset.flags.feeBps = 0

/-- Wrapper-free composed Cap Protocol system (`stepMintRedeem` + `stepAgentSlash`). -/
def capSystem (init : CapWorld → Prop) : EvmSystem CapWorld (Action2 MintRedeemAction AgentSlashAction) :=
  compose2 init stepMintRedeem stepAgentSlash

private theorem sum_upd (bal : CapAccount → Nat) (a : CapAccount) (v : Nat) :
    sumCUsd (updBal bal a v) + bal a = sumCUsd bal + v ∧ bal a ≤ sumCUsd bal := by
  cases a <;> simp [sumCUsd, updBal] <;> omega

theorem stepMintRedeem_preserves_inv (s : CapWorld) (act : MintRedeemAction) (s' : CapWorld)
    (hInv : CapGlobalInv s) (hStep : stepMintRedeem s act = .ok s') : CapGlobalInv s' := by
  rcases hInv with ⟨hSum, hBack, hFee0⟩
  cases act with
  | mint receiver amountIn fee =>
      simp only [stepMintRedeem] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hAmt, hStep⟩
      injection hStep with hEq; subst hEq
      have hFeeLt : fee < amountIn := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hAmt; omega
      have hDel : amountIn - (amountIn * s.asset.flags.feeBps) / 10000 = amountIn := by
        rw [hFee0]; simp
      have ⟨h1, _⟩ := sum_upd s.userCUsd receiver (s.userCUsd receiver + (amountIn - fee))
      by_cases hF : fee > 0
      · simp only [CapGlobalInv, hF, ↓reduceIte]
        have ⟨h2, _⟩ := sum_upd (updBal s.userCUsd receiver (s.userCUsd receiver + (amountIn - fee)))
          .insuranceFund (updBal s.userCUsd receiver (s.userCUsd receiver + (amountIn - fee)) .insuranceFund + fee)
        exact ⟨by omega, by omega, hFee0⟩
      · simp only [CapGlobalInv, hF, ↓reduceIte]
        exact ⟨by omega, by omega, hFee0⟩
  | burn caller amountIn fee =>
      simp only [stepMintRedeem] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRes, hStep⟩
      injection hStep with hEq; subst hEq; simp only [CapGlobalInv]
      have ⟨h1, hLe⟩ := sum_upd s.userCUsd caller (s.userCUsd caller - amountIn)
      exact ⟨by omega, by omega, hFee0⟩
  | transfer sender recipient amount =>
      simp only [stepMintRedeem] at hStep
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp [hEqAcc] at hStep; subst hStep; exact ⟨hSum, hBack, hFee0⟩
      · simp [hEqAcc] at hStep; subst hStep; simp only [CapGlobalInv]
        have ⟨h1, _⟩ := sum_upd s.userCUsd sender (s.userCUsd sender - amount)
        have ⟨h2, _⟩ := sum_upd (updBal s.userCUsd sender (s.userCUsd sender - amount))
          recipient (updBal s.userCUsd sender (s.userCUsd sender - amount) recipient + amount)
        exact ⟨by omega, hBack, hFee0⟩
  | setPaused p =>
      simp only [stepMintRedeem] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSum, hBack, hFee0⟩

theorem stepAgentSlash_preserves_inv (s : CapWorld) (act : AgentSlashAction) (s' : CapWorld)
    (hInv : CapGlobalInv s) (hStep : stepAgentSlash s act = .ok s') : CapGlobalInv s' := by
  rcases hInv with ⟨hSum, hBack, hFee0⟩
  cases act with
  | borrow amount =>
      simp only [stepAgentSlash] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hRes, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [CapGlobalInv]
      exact ⟨hSum, by omega, hFee0⟩
  | repay amount =>
      simp only [stepAgentSlash] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [CapGlobalInv]
      exact ⟨hSum, by omega, hFee0⟩
  | liquidateAndSlash amount =>
      simp only [stepAgentSlash] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [CapGlobalInv]
      exact ⟨hSum, by omega, hFee0⟩
  | updateCoverage newCoverage =>
      simp only [stepAgentSlash] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSum, hBack, hFee0⟩

/-- **Inductive cUSD Vault Backing Conservation Theorem** (`compose2_inductive_invariant`). -/
theorem cap_solvency_inductive (init : CapWorld → Prop) (hInit : ∀ s, init s → CapGlobalInv s) :
    ∀ s, Reachable (capSystem init) s → CapGlobalInv s :=
  compose2_inductive_invariant init CapGlobalInv stepMintRedeem stepAgentSlash
    hInit stepMintRedeem_preserves_inv stepAgentSlash_preserves_inv

def witnessCapState : CapWorld := {
  cUsdTotalSupply := 1_000, vaultCollateralBal := 1_000, agentBorrowed := 0,
  restakedCoverage := 1_000, paused := false,
  userCUsd := fun a => if a == .alice then 1_000 else 0, asset := specUsdc }

def witnessUtilized : CapWorld := { witnessCapState with
  vaultCollateralBal := 200, agentBorrowed := 800 }

def witnessSlashed : CapWorld := { witnessUtilized with
  agentBorrowed := 0, vaultCollateralBal := 1_000, restakedCoverage := 200 }

def witnessBurned : CapWorld := { witnessSlashed with
  cUsdTotalSupply := witnessSlashed.cUsdTotalSupply - 500, vaultCollateralBal := witnessSlashed.vaultCollateralBal - 500,
  userCUsd := updBal witnessSlashed.userCUsd .alice (witnessSlashed.userCUsd .alice - 500) }

def witnessNoCoverage : CapWorld := { witnessUtilized with restakedCoverage := 0 }

theorem witnessCapState_valid : CapGlobalInv witnessCapState := ⟨rfl, by decide, rfl⟩

/-- **Real Seam / Counterexample Theorem** (`VaultLogic.sol:148, 191, 311-316`, `LiquidationLogic.sol:97-100`,
    `Delegation.sol:39-52`):
    1. Agent borrow utilization (`agentBorrowed = 800`, `vaultCollateralBal = 200`) preserves `CapGlobalInv`
       yet blocks Alice's instant `burn` for `500` with `InsufficientReserves`.
    2. Restaker slashing (`liquidateAndSlash 800`) consumes `restakedCoverage` (`1000 → 200`) to restore
       Vault liquidity and unblock Alice's `burn`.
    3. If `restakedCoverage` drops to `0` (`updateCoverage 0`), slashing reverts `NoSlashableCollateral`,
       leaving instant `burn` blocked despite `CapGlobalInv` holding on paper. -/
theorem counterexample_cap_utilization_and_default_seam :
    CapGlobalInv witnessCapState ∧
    (∃ s1, stepAgentSlash witnessCapState (.borrow 800) = .ok s1 ∧ CapGlobalInv s1 ∧
      s1.vaultCollateralBal < 500 ∧
      stepMintRedeem s1 (.burn .alice 500 0) = .error (.Revert "InsufficientReserves") ∧
      (∃ s2 s3, stepAgentSlash s1 (.liquidateAndSlash 800) = .ok s2 ∧ CapGlobalInv s2 ∧
        s2.restakedCoverage < s1.restakedCoverage ∧
        stepMintRedeem s2 (.burn .alice 500 0) = .ok s3 ∧ CapGlobalInv s3) ∧
      (∃ sBad, stepAgentSlash s1 (.updateCoverage 0) = .ok sBad ∧ CapGlobalInv sBad ∧
        stepAgentSlash sBad (.liquidateAndSlash 800) = .error (.Revert "NoSlashableCollateral"))) := by
  have h1 : stepAgentSlash witnessCapState (.borrow 800) = .ok witnessUtilized := by
    simp [stepAgentSlash, witnessCapState, witnessUtilized]
  have h2 : stepAgentSlash witnessUtilized (.liquidateAndSlash 800) = .ok witnessSlashed := by
    simp [stepAgentSlash, witnessUtilized, witnessSlashed, witnessCapState]
  have h3 : stepMintRedeem witnessSlashed (.burn .alice 500 0) = .ok witnessBurned := by
    unfold stepMintRedeem witnessBurned
    simp [witnessSlashed, witnessUtilized, witnessCapState]
  have hBad : stepAgentSlash witnessUtilized (.updateCoverage 0) = .ok witnessNoCoverage := rfl
  have hInv1 := stepAgentSlash_preserves_inv _ _ _ witnessCapState_valid h1
  have hInv2 := stepAgentSlash_preserves_inv _ _ _ hInv1 h2
  have hInv3 := stepMintRedeem_preserves_inv _ _ _ hInv2 h3
  have hInvBad := stepAgentSlash_preserves_inv _ _ _ hInv1 hBad
  exact ⟨witnessCapState_valid, witnessUtilized, h1, hInv1, by decide,
    by simp [stepMintRedeem, witnessUtilized, witnessCapState],
    ⟨witnessSlashed, witnessBurned, h2, hInv2, by decide, h3, hInv3⟩,
    ⟨witnessNoCoverage, hBad, hInvBad, by simp [stepAgentSlash, witnessNoCoverage, witnessUtilized, witnessCapState]⟩⟩

end Evm.Protocols.CapProtocol
