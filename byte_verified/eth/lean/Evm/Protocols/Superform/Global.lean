/-
  Evm/Protocols/Superform/Global.lean — Formal Verification of Superform
  (`SuperformRouter.sol` + `BaseRouterImplementation.sol` + `BaseForm.sol` +
   `forms/ERC4626Form.sol` + `forms/ERC4626FormImplementation.sol` + `SuperPositions.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next85/superform/src/`):
    - `SuperformRouter.sol`: `singleDirectSingleVaultDeposit` (`L32-41`),
      `singleDirectSingleVaultWithdraw` (`L124-133`)
    - `BaseRouterImplementation.sol`: `_singleDirectSingleVaultDeposit` (`L150-189`),
      `_singleDirectSingleVaultWithdraw` (`L380-419`, `burnSingle` `L399-401`),
      `_directSingleDeposit` (`L661-693`, `mintSingle` `L687-692`), `_directSingleWithdraw` (`L781-798`)
    - `BaseForm.sol`: `notPaused` (`L43-60`), `directDepositIntoVault` (`L171-183`),
      `directWithdrawFromVault` (`L186-200`, `EmergencyQueue` `L198`),
      `forwardDustToPaymaster` (`L251-254`, `CANNOT_FORWARD_4646_TOKEN` `L252`)
    - `forms/ERC4626Form.sol`: `_directDepositIntoVault` (`L29-38`), `_directWithdrawFromVault` (`L54-63`)
    - `forms/ERC4626FormImplementation.sol`: `ENTIRE_SLIPPAGE = 10_000` (`L29`),
      `_processDirectDeposit` (`L155-243`, `L230-235`), `_processDirectWithdraw` (`L273-332`, `L327-331`),
      `_depositAndValidate` (`L406-427`), `_withdrawAndValidate` (`L429-453`)
    - `SuperPositions.sol`: `mintSingle` (`L169-171`), `burnSingle` (`L188-190`)
  Composes raw `stepDepositWithdraw` + `stepUnderlyingVault` via `compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Superform
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive SuperformAccount where | alice | bob | keeper deriving DecidableEq, Repr, Inhabited

def ENTIRE_SLIPPAGE : Nat := 10_000   -- 100% bps denominator (`ERC4626FormImplementation.sol:29`)

/-- Global Superform (`SuperformRouter` + `ERC4626Form` + `SuperPositions` + underlying ERC-4626) state. -/
structure SuperformWorld where
  vaultSharesHeld     : Nat                      -- `IERC4626(vault).balanceOf(address(this))` (`L102`)
  superPositionSupply : Nat                      -- `SuperPositions` ERC-1155A supply (`SuperPositions.sol:28`)
  maxSlippageBps      : Nat                      -- slippage tolerance in bps (`L422, 446`)
  paused              : Bool                     -- `isFormImplementationPaused` (`BaseForm.sol:55`)
  userSuperPositions  : SuperformAccount → Nat   -- `SuperPositions.balanceOf(user, superformId)`
  vaultPaused         : Bool                     -- underlying ERC-4626 vault pause / freeze
  vaultLiquidity      : Nat                      -- underlying ERC-4626 vault liquid assets for `v.redeem`
  vaultSharePriceBps  : Nat                      -- underlying ERC-4626 share price in bps (`10_000` = 1.0x)
  asset               : TokenSpec                -- underlying vault ERC-20 asset risk profile

def updAcc {α : Type} (f : SuperformAccount → α) (a : SuperformAccount) (v : α) : SuperformAccount → α :=
  fun x => if x == a then v else f x

def sumUserSP (s : SuperformWorld) : Nat :=
  s.userSuperPositions .alice + s.userSuperPositions .bob + s.userSuperPositions .keeper

inductive DepositWithdrawAction where
  | directDeposit (a : SuperformAccount) (amount expectedShares : Nat)
  | directWithdraw (a : SuperformAccount) (shares expectedAssets : Nat)
  | directWithdrawRetain4626 (a : SuperformAccount) (shares : Nat)
  | transferSP (src dst : SuperformAccount) (shares : Nat)
  deriving DecidableEq, Repr

inductive UnderlyingVaultAction where
  | setFormPaused (p : Bool)
  | setVaultPaused (p : Bool)
  | updateVaultSharePrice (newPriceBps : Nat)
  | drainVaultLiquidity (amount : Nat)
  | donateVaultShares (extraShares : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: raw `SuperformRouter` + `ERC4626Form` + `SuperPositions` deposit/withdraw/transfer. -/
def stepDepositWithdraw (s : SuperformWorld) (act : DepositWithdrawAction) : RuntimeResult SuperformWorld :=
  match act with
  | .directDeposit a amount expectedShares =>
      if s.paused then .error (.Revert "PAUSED")                                      -- `BaseForm.sol:58`
      else if s.vaultPaused then .error (.Revert "UnderlyingVaultPaused")             -- `L416` (`v.deposit`)
      else if amount == 0 then .error (.Revert "INVALID_SUPERFORMS_DATA")             -- `BaseRouterImplementation.sol:166`
      else if s.vaultSharePriceBps == 0 then .error (.Revert "VaultZeroPrice")
      else
        let shares := (amount * ENTIRE_SLIPPAGE) / s.vaultSharePriceBps
        if shares == 0 then .error (.Revert "ZeroShares")
        else if ENTIRE_SLIPPAGE * shares < expectedShares * (ENTIRE_SLIPPAGE - s.maxSlippageBps) then
          .error (.Revert "VAULT_IMPLEMENTATION_FAILED")                              -- `L421-425`
        else
          .ok { s with vaultSharesHeld := s.vaultSharesHeld + shares,
                       superPositionSupply := s.superPositionSupply + shares,
                       userSuperPositions := updAcc s.userSuperPositions a (s.userSuperPositions a + shares),
                       vaultLiquidity := s.vaultLiquidity + amount }
  | .directWithdraw a shares expectedAssets =>
      if s.paused then .error (.Revert "QueuedInEmergencyQueue")                      -- `BaseForm.sol:198`
      else if shares == 0 then .error (.Revert "INVALID_SUPERFORMS_DATA")             -- `BaseRouterImplementation.sol:396`
      else if s.userSuperPositions a < shares then .error (.Revert "InsufficientSuperPositions") -- `L399-401`
      else if s.vaultPaused then .error (.Revert "UnderlyingVaultPaused")             -- `L440` (`v.redeem`)
      else
        let assets := (shares * s.vaultSharePriceBps) / ENTIRE_SLIPPAGE
        if assets == 0 then .error (.Revert "WITHDRAW_ZERO_COLLATERAL")               -- `L452`
        else if assets > s.vaultLiquidity then .error (.Revert "UnderlyingVaultIlliquid")
        else if ENTIRE_SLIPPAGE * assets < expectedAssets * (ENTIRE_SLIPPAGE - s.maxSlippageBps) then
          .error (.Revert "VAULT_IMPLEMENTATION_FAILED")                              -- `L445-449`
        else if shares > s.vaultSharesHeld then .error (.Revert "InsufficientVaultShares")
        else
          .ok { s with vaultSharesHeld := s.vaultSharesHeld - shares,
                       superPositionSupply := s.superPositionSupply - shares,
                       userSuperPositions := updAcc s.userSuperPositions a (s.userSuperPositions a - shares),
                       vaultLiquidity := s.vaultLiquidity - assets }
  | .directWithdrawRetain4626 a shares =>
      if s.paused then .error (.Revert "QueuedInEmergencyQueue")                      -- `BaseForm.sol:198`
      else if shares == 0 then .error (.Revert "INVALID_SUPERFORMS_DATA")
      else if s.userSuperPositions a < shares then .error (.Revert "InsufficientSuperPositions")
      else if shares > s.vaultSharesHeld then .error (.Revert "InsufficientVaultShares")
      else
        .ok { s with vaultSharesHeld := s.vaultSharesHeld - shares,                   -- `L327-331` (`v.safeTransfer`)
                     superPositionSupply := s.superPositionSupply - shares,
                     userSuperPositions := updAcc s.userSuperPositions a (s.userSuperPositions a - shares) }
  | .transferSP src dst shares =>
      if s.userSuperPositions src < shares then .error (.Revert "InsufficientSuperPositions")
      else if src == dst then .ok s
      else
        let u1 := updAcc s.userSuperPositions src (s.userSuperPositions src - shares)
        .ok { s with userSuperPositions := updAcc u1 dst (u1 dst + shares) }

/-- Subsystem B: raw underlying ERC-4626 vault & form governance state transitions. -/
def stepUnderlyingVault (s : SuperformWorld) (act : UnderlyingVaultAction) : RuntimeResult SuperformWorld :=
  match act with
  | .setFormPaused p            => .ok { s with paused := p }
  | .setVaultPaused p           => .ok { s with vaultPaused := p }
  | .updateVaultSharePrice bps  => .ok { s with vaultSharePriceBps := bps }
  | .drainVaultLiquidity amount =>
      if amount > s.vaultLiquidity then .error (.Revert "ExceedsLiquidity")
      else .ok { s with vaultLiquidity := s.vaultLiquidity - amount }
  | .donateVaultShares extra    => .ok { s with vaultSharesHeld := s.vaultSharesHeld + extra }

/-- Global SuperPosition 1:1 Underlying Vault Share Conservation Invariant. -/
def SuperformGlobalInv (s : SuperformWorld) : Prop :=
  s.vaultSharesHeld ≥ s.superPositionSupply ∧
  s.superPositionSupply = sumUserSP s ∧
  s.maxSlippageBps ≤ ENTIRE_SLIPPAGE

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepDepositWithdraw_preserves_inv (s : SuperformWorld) (act : DepositWithdrawAction)
    (s' : SuperformWorld) (hInv : SuperformGlobalInv s)
    (hStep : stepDepositWithdraw s act = .ok s') : SuperformGlobalInv s' := by
  rcases hInv with ⟨hBack, hSum, hSlip⟩
  cases act with
  | directDeposit a amount expectedShares =>
      simp only [stepDepositWithdraw] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      cases a <;> (refine ⟨by dsimp only; omega, ?_, hSlip⟩; simp [sumUserSP, updAcc] at hSum ⊢; omega)
  | directWithdraw a shares expectedAssets =>
      simp only [stepDepositWithdraw] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      cases a <;> (refine ⟨by dsimp only; simp [sumUserSP] at hSum; omega, ?_, hSlip⟩;
                   simp [sumUserSP, updAcc] at hSum ⊢; omega)
  | directWithdrawRetain4626 a shares =>
      simp only [stepDepositWithdraw] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      cases a <;> (refine ⟨by dsimp only; simp [sumUserSP] at hSum; omega, ?_, hSlip⟩;
                   simp [sumUserSP, updAcc] at hSum ⊢; omega)
  | transferSP src dst shares =>
      simp only [stepDepositWithdraw] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : src = dst
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq; exact ⟨hBack, hSum, hSlip⟩
      · simp only [beq_false_of_ne hEqAcc, Bool.false_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; subst hEq
        cases src <;> cases dst <;> try exact absurd rfl hEqAcc
        all_goals (refine ⟨hBack, ?_, hSlip⟩; simp [sumUserSP, updAcc] at hSum ⊢; omega)

theorem stepUnderlyingVault_preserves_inv (s : SuperformWorld) (act : UnderlyingVaultAction)
    (s' : SuperformWorld) (hInv : SuperformGlobalInv s)
    (hStep : stepUnderlyingVault s act = .ok s') : SuperformGlobalInv s' := by
  rcases hInv with ⟨hBack, hSum, hSlip⟩
  cases act with
  | setFormPaused _ => simp only [stepUnderlyingVault] at hStep; injection hStep with hEq; subst hEq; exact ⟨hBack, hSum, hSlip⟩
  | setVaultPaused _ => simp only [stepUnderlyingVault] at hStep; injection hStep with hEq; subst hEq; exact ⟨hBack, hSum, hSlip⟩
  | updateVaultSharePrice _ => simp only [stepUnderlyingVault] at hStep; injection hStep with hEq; subst hEq; exact ⟨hBack, hSum, hSlip⟩
  | drainVaultLiquidity _ =>
      simp only [stepUnderlyingVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hBack, hSum, hSlip⟩
  | donateVaultShares _ =>
      simp only [stepUnderlyingVault] at hStep; injection hStep with hEq; subst hEq
      exact ⟨by dsimp only; omega, hSum, hSlip⟩

/-- **Global Composition Theorem (SuperPosition 1:1 Underlying Vault Share Conservation)**:
    Arbitrary interleavings of `stepDepositWithdraw` and `stepUnderlyingVault` preserve
    `SuperformGlobalInv` (`vaultSharesHeld ≥ superPositionSupply = sumUserSP`) with 0 wrappers. -/
theorem superform_share_backing_inductive (init : SuperformWorld → Prop)
    (hInit : ∀ s, init s → SuperformGlobalInv s) :
    ∀ s, Reachable (compose2 init stepDepositWithdraw stepUnderlyingVault) s → SuperformGlobalInv s :=
  compose2_inductive_invariant init SuperformGlobalInv stepDepositWithdraw stepUnderlyingVault
    hInit stepDepositWithdraw_preserves_inv stepUnderlyingVault_preserves_inv

/-- Concrete initial Superform state (1.0x vault share price, 5% max slippage, unpaused). -/
def initSuperformWorld : SuperformWorld :=
  { vaultSharesHeld := 0, superPositionSupply := 0, maxSlippageBps := 500, paused := false,
    userSuperPositions := fun _ => 0, vaultPaused := false, vaultLiquidity := 0,
    vaultSharePriceBps := 10_000,
    asset := { tokenAddr := addr 0xA0b8, flags := { hasBlacklist := true, isUpgradeable := true } } }

/-- **Real Seam / Counterexample Theorem (Underlying ERC-4626 Vault Contagion)**:
    Even while Superform maintains exact 1:1 SuperPosition-to-vault-share backing (`SuperformGlobalInv`),
    underlying ERC-4626 vault contagion propagates directly to redemptions (`ERC4626FormImplementation.sol:429-453`):
      1. Vault share price drops 20% (`10_000 -> 8_000` bps), exceeding 5% `maxSlippageBps` ->
         `directWithdraw` reverts `VAULT_IMPLEMENTATION_FAILED` (`L445-449`).
      2. Vault pauses (`vaultPaused = true`) -> even accepting the 20% loss (`expectedAssets = 800`),
         `directWithdraw` reverts `UnderlyingVaultPaused` (`L440`), trapping Alice's 1000 SuperPositions. -/
theorem counterexample_superform_underlying_vault_contagion_seam :
    ∃ s1 s2 s3,
      SuperformGlobalInv initSuperformWorld ∧
      stepDepositWithdraw initSuperformWorld (.directDeposit .alice 1000 1000) = .ok s1 ∧
      s1.vaultSharesHeld = 1000 ∧ s1.superPositionSupply = 1000 ∧
      stepUnderlyingVault s1 (.updateVaultSharePrice 8000) = .ok s2 ∧
      stepDepositWithdraw s2 (.directWithdraw .alice 1000 1000) =
        .error (.Revert "VAULT_IMPLEMENTATION_FAILED") ∧
      stepUnderlyingVault s2 (.setVaultPaused true) = .ok s3 ∧
      SuperformGlobalInv s3 ∧
      stepDepositWithdraw s3 (.directWithdraw .alice 1000 800) =
        .error (.Revert "UnderlyingVaultPaused") := by
  let s1 : SuperformWorld :=
    { initSuperformWorld with
        vaultSharesHeld := 1000, superPositionSupply := 1000,
        userSuperPositions := updAcc initSuperformWorld.userSuperPositions .alice 1000,
        vaultLiquidity := 1000 }
  let s2 : SuperformWorld := { s1 with vaultSharePriceBps := 8000 }
  let s3 : SuperformWorld := { s2 with vaultPaused := true }
  refine ⟨s1, s2, s3, ?_, ?_, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide⟩
  · simp [stepDepositWithdraw, initSuperformWorld, s1, ENTIRE_SLIPPAGE]
  · simp [stepDepositWithdraw, initSuperformWorld, s1, s2, updAcc, ENTIRE_SLIPPAGE]
  · exact ⟨by decide, by decide, by decide⟩
  · simp [stepDepositWithdraw, initSuperformWorld, s1, s2, s3, updAcc]

end Evm.Protocols.Superform
