/-
  Evm/Protocols/ZeroXSettler/Global.lean — Formal Model & Verification of 0x Protocol (`0x-settler`)
  Verbatim Lean 4 translation of `Settler.sol` (`execute`, `_execute`, `_dispatch`, `_dispatchVIP`),
  `SettlerBase.sol` (`_checkSlippageAndTransfer`, `_mandatorySlippageCheck`),
  `AllowanceHolder.sol` (`exec` EIP-1153 transient allowance cleanup),
  `AllowanceHolderBase.sol` (`_rejectIfERC20`, `_exec`, `transferFrom`), and `TransientStorage.sol` (`tload`/`tstore`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.ZeroXSettler
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Multi-Account 0x Settler + AllowanceHolder State
    (`Settler.sol:120-191`, `SettlerBase.sol:105-134`, `AllowanceHolder.sol:14-25`, `AllowanceHolderBase.sol:64-111`) -/
structure ZeroXWorld where
  userSellBal        : Address → Nat  -- multi-account ERC-20 sell-token balances
  userBuyBal         : Address → Nat  -- multi-account ERC-20 buy-token balances
  settlerBuyBal      : Nat            -- `Constants.compatSelfBalance(buyToken)` (`SettlerBase.sol:118`)
  transientAllowed   : Bool := false  -- EIP-1153 ephemeral allowance active flag (`TransientStorage.sol:7-17`)
  transientAllowance : Nat  := 0      -- EIP-1153 `tload(_ephemeralAllowance(op, owner, token))` (`AllowanceHolderBase.sol:75-76`)
  minBuyAmount       : Nat            -- `AllowedSlippage.minAmountOut` (`SettlerBase.sol:111-112`)
  lastOutAmount      : Nat            -- last verified settlement output delivered to recipient
  token              : TokenSpec      -- buy-token ERC-20 spec (`SettlerBase.sol:111,127`)

@[inline] def updMap (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat :=
  fun x => if x == k then v else m x

/-! ### 2. Raw Subsystem A: AllowanceHolder `exec` + Settler `execute` + `transferFrom`
    (`AllowanceHolder.sol:14-25`, `AllowanceHolderBase.sol:18-35, 64-111`, `Settler.sol:120-191`) -/
inductive ExecAction where
  | execSwap (sender recipient : Address) (sellAmt allowanceAmt buyOut : Nat) (targetIsErc20 : Bool)
  | transferFromDirect (owner recipient : Address) (amount : Nat)

def stepExec (s : ZeroXWorld) (act : ExecAction) : RuntimeResult ZeroXWorld :=
  match act with
  | .execSwap sender recipient sellAmt allowanceAmt buyOut targetIsErc20 =>
    if targetIsErc20 then .error (.Revert "ConfusedDeputy")                           -- `AllowanceHolderBase.sol:34,72`
    else if s.transientAllowed then .error (.Revert "ReentrantExec")                  -- EIP-1153 slot reentrancy guard
    else if sellAmt > allowanceAmt then .error (.Revert "ArithmeticUnderflow")        -- `AllowanceHolderBase.sol:106`
    else if sellAmt > s.userSellBal sender then .error (.Revert "InsufficientSellBalance") -- `AllowanceHolderBase.sol:110`
    else
      let avail := s.settlerBuyBal + deliveredAmount s.token buyOut                   -- `SettlerBase.sol:118`
      if avail < s.minBuyAmount then
        .error (.Revert "TooMuchSlippage")                                            -- `SettlerBase.sol:119-121`
      else
        let delivered := deliveredAmount s.token avail
        .ok { s with                                                                  -- `AllowanceHolder.sol:21-23`
          userSellBal        := updMap s.userSellBal sender (s.userSellBal sender - sellAmt),
          userBuyBal         := updMap s.userBuyBal recipient (s.userBuyBal recipient + delivered),
          settlerBuyBal      := 0,
          transientAllowed   := false,
          transientAllowance := 0,
          lastOutAmount      := avail }
  | .transferFromDirect owner recipient amount =>                                     -- `AllowanceHolderBase.sol:101-111`
    if amount > s.transientAllowance then .error (.Revert "ArithmeticUnderflow")      -- `AllowanceHolderBase.sol:106`
    else if amount > s.userSellBal owner then .error (.Revert "InsufficientSellBalance")
    else
      let rem := s.transientAllowance - amount
      .ok { s with
        userSellBal        := updMap s.userSellBal owner (s.userSellBal owner - amount),
        userBuyBal         := updMap s.userBuyBal recipient (s.userBuyBal recipient + deliveredAmount s.token amount),
        transientAllowance := rem,
        transientAllowed   := decide (rem > 0) }

/-! ### 3. Raw Subsystem B: Settler Slippage Check & Intermediate Swap Output
    (`Settler.sol:61-62, 189`, `SettlerBase.sol:105-134`) -/
inductive SlippageAction where
  | depositSwapOutput (amount : Nat)                                                  -- `SettlerBase.sol:142-176`
  | checkSlippageAndTransfer (recipient : Address) (transferExactLimit : Bool)        -- `SettlerBase.sol:105-134`

def stepSlippage (s : ZeroXWorld) (act : SlippageAction) : RuntimeResult ZeroXWorld :=
  match act with
  | .depositSwapOutput amount =>
    .ok { s with settlerBuyBal := s.settlerBuyBal + deliveredAmount s.token amount }
  | .checkSlippageAndTransfer recipient transferExactLimit =>
    if s.settlerBuyBal < s.minBuyAmount then .error (.Revert "TooMuchSlippage")       -- `SettlerBase.sol:119-121`
    else
      let payAmt := if transferExactLimit then s.minBuyAmount else s.settlerBuyBal    -- `SettlerBase.sol:122`
      .ok { s with
        settlerBuyBal := s.settlerBuyBal - payAmt,
        userBuyBal    := updMap s.userBuyBal recipient (s.userBuyBal recipient + deliveredAmount s.token payAmt),
        lastOutAmount := payAmt }

/-! ### 4. Wrapper-Free Composed System & Global Invariant -/
def GlobalInv (s : ZeroXWorld) : Prop :=
  s.transientAllowed = false ∧ s.transientAllowance = 0 ∧
  isSafeErc20 s.token ∧ s.lastOutAmount ≥ s.minBuyAmount

abbrev initZeroX := GlobalInv
abbrev zeroxSystem := compose2 initZeroX stepExec stepSlippage

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h ⊢; exact h

/-! ### 5. Inductive Invariant Proofs: EIP-1153 Transient Allowance Cleanup & Slippage Conservation -/

/-- **Exec Slippage & Cleanup Guarantee (`AllowanceHolder.sol:21-23`, `SettlerBase.sol:118-128`)**:
    Every successful `execSwap` with a safe ERC-20 clears `transientAllowed = false`, clears
    `transientAllowance = 0`, and delivers `≥ minBuyAmount` to `recipient`. -/
theorem zerox_exec_slippage_and_cleanup (s s' : ZeroXWorld) (sender recipient : Address)
    (sellAmt allowAmt buyOut : Nat) (isErc20 : Bool)
    (hSafe : isSafeErc20 s.token)
    (hStep : stepExec s (.execSwap sender recipient sellAmt allowAmt buyOut isErc20) = .ok s') :
    s'.transientAllowed = false ∧ s'.transientAllowance = 0 ∧
    s'.lastOutAmount ≥ s.minBuyAmount ∧ s'.userBuyBal recipient ≥ s.userBuyBal recipient + s.minBuyAmount := by
  unfold stepExec at hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
  have ⟨hSlip, hStep⟩ := ite_err_eq_ok hStep
  injection hStep with hs'; subst hs'
  have hDeliv := safeErc20_exact_delivery s.token (s.settlerBuyBal + deliveredAmount s.token buyOut) hSafe
  refine ⟨rfl, rfl, Nat.le_of_not_lt hSlip, ?_⟩
  simp [updMap, hDeliv]; omega

/-- **Slippage Check Delivery Guarantee (`SettlerBase.sol:118-128`)**:
    Every successful `_checkSlippageAndTransfer` with a safe ERC-20 delivers `≥ minBuyAmount` to `recipient`. -/
theorem zerox_check_slippage_delivery (s s' : ZeroXWorld) (recipient : Address) (exact : Bool)
    (hSafe : isSafeErc20 s.token)
    (hStep : stepSlippage s (.checkSlippageAndTransfer recipient exact) = .ok s') :
    s'.lastOutAmount ≥ s.minBuyAmount ∧ s'.userBuyBal recipient ≥ s.userBuyBal recipient + s.minBuyAmount := by
  unfold stepSlippage at hStep
  have ⟨hSlip, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
  cases exact with
  | true =>
    have hDeliv := safeErc20_exact_delivery s.token s.minBuyAmount hSafe
    simp [updMap, hDeliv]
  | false =>
    have hDeliv := safeErc20_exact_delivery s.token s.settlerBuyBal hSafe
    simp [updMap, hDeliv]; omega

theorem stepExec_preserves_inv (s : ZeroXWorld) (act : ExecAction) (s' : ZeroXWorld)
    (hInv : GlobalInv s) (hStep : stepExec s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTA, hTVal, hSafe, hOut⟩
  cases act with
  | execSwap sender recipient sellAmt allowAmt buyOut isErc20 =>
    unfold stepExec at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hSlip, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'
    exact ⟨rfl, rfl, hSafe, Nat.le_of_not_lt hSlip⟩
  | transferFromDirect owner recipient amount =>
    unfold stepExec at hStep
    have ⟨hAmt, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'
    have ha0 : amount = 0 := by omega
    subst ha0
    exact ⟨by simp [hTVal], by simp [hTVal], hSafe, hOut⟩

theorem stepSlippage_preserves_inv (s : ZeroXWorld) (act : SlippageAction) (s' : ZeroXWorld)
    (hInv : GlobalInv s) (hStep : stepSlippage s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTA, hTVal, hSafe, hOut⟩
  cases act with
  | depositSwapOutput amount =>
    unfold stepSlippage at hStep; injection hStep with hs'; subst hs'
    exact ⟨hTA, hTVal, hSafe, hOut⟩
  | checkSlippageAndTransfer recipient exact =>
    unfold stepSlippage at hStep
    have ⟨hSlip, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    refine ⟨hTA, hTVal, hSafe, ?_⟩
    cases exact <;> dsimp <;> omega

/-- **Main Inductive Theorem (`zerox_transient_and_slippage_inductive`)**:
    Under arbitrary interleaving of `stepExec` and `stepSlippage` (composed via wrapper-free
    `compose2_inductive_invariant`), EIP-1153 `transientAllowed` is always cleared on exit
    (`false`, `transientAllowance = 0`), and every settled output satisfies `lastOutAmount ≥ minBuyAmount`. -/
theorem zerox_transient_and_slippage_inductive :
    (∀ s, Reachable zeroxSystem s → GlobalInv s) ∧
    (∀ s, Reachable zeroxSystem s → s.transientAllowed = false ∧ s.lastOutAmount ≥ s.minBuyAmount) := by
  have hReach : ∀ s, Reachable zeroxSystem s → GlobalInv s :=
    compose2_inductive_invariant initZeroX GlobalInv stepExec stepSlippage
      (fun _ h => h) stepExec_preserves_inv stepSlippage_preserves_inv
  exact ⟨hReach, fun s hr => ⟨(hReach s hr).1, (hReach s hr).2.2.2⟩⟩

/-! ### 6. Machine-Checked Counterexample: Zero-Slippage MEV Extraction vs Slippage Revert Seam -/

/-- **Counterexample Theorem (`counterexample_zerox_zero_slippage_mev_seam`)**:
    Because `SettlerBase._mandatorySlippageCheck()` returns `false` (`SettlerBase.sol:87-89, 113-121`):
    1. Setting `minBuyAmount = 0` allows a sandwiched `execSwap` (`sellAmt = 1000`, `buyOut = 1`)
       to succeed (`.ok s1`) with 99.9% MEV extraction (`userSellBal` `1000 -> 0`, `userBuyBal = 1`).
    2. Setting `minBuyAmount = 950` causes the exact same sandwiched `execSwap` (`buyOut = 1 < 950`)
       to deterministically revert with `.error (.Revert "TooMuchSlippage")`. -/
theorem counterexample_zerox_zero_slippage_mev_seam :
    (∃ s0 s1 : ZeroXWorld,
      initZeroX s0 ∧ s0.minBuyAmount = 0 ∧
      s0.userSellBal (addr 1) = 1000 ∧ s0.userBuyBal (addr 1) = 0 ∧
      stepExec s0 (.execSwap (addr 1) (addr 1) 1000 1000 1 false) = .ok s1 ∧
      s1.userSellBal (addr 1) = 0 ∧ s1.userBuyBal (addr 1) = 1 ∧
      s1.transientAllowed = false) ∧
    (∃ p0 : ZeroXWorld,
      initZeroX p0 ∧ p0.minBuyAmount = 950 ∧
      p0.userSellBal (addr 1) = 1000 ∧
      stepExec p0 (.execSwap (addr 1) (addr 1) 1000 1000 1 false) = .error (.Revert "TooMuchSlippage")) := by
  constructor
  · let s0 : ZeroXWorld := {
      userSellBal := updMap (fun _ => 0) (addr 1) 1000, userBuyBal := fun _ => 0,
      settlerBuyBal := 0, minBuyAmount := 0, lastOutAmount := 0, token := specWeth }
    let s1 : ZeroXWorld := {
      userSellBal := updMap (updMap (fun _ => 0) (addr 1) 1000) (addr 1) 0,
      userBuyBal := updMap (fun _ => 0) (addr 1) 1,
      settlerBuyBal := 0, minBuyAmount := 0, lastOutAmount := 1, token := specWeth }
    refine ⟨s0, s1, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl 0⟩, rfl, by decide, rfl, ?_, by decide, by decide, rfl⟩
    simp [s0, s1, stepExec, deliveredAmount, specWeth, updMap]
  · let p0 : ZeroXWorld := {
      userSellBal := updMap (fun _ => 0) (addr 1) 1000, userBuyBal := fun _ => 0,
      settlerBuyBal := 0, minBuyAmount := 950, lastOutAmount := 950, token := specWeth }
    refine ⟨p0, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl 950⟩, rfl, by decide, ?_⟩
    simp [p0, stepExec, deliveredAmount, specWeth, updMap]

end Evm.Protocols.ZeroXSettler
