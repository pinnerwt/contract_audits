/-
  Evm/Protocols/OlympusV3/Global.lean — Formal Verification of Olympus V3 Bophades
  Audited Solidity (`/home/pgi/trading/audits/evm-next165/olympus-v3/src/`):
    - `Kernel.sol`: `Module.permissioned` (`L114-120`), `Kernel.modulePermissions` (`L214`),
      `executeAction` (`L247-272`), `_activatePolicy` (`L303-330`), `_deactivatePolicy` (`L332-350`), `_setPolicyPermissions` (`L396-414`)
    - `modules/TRSRY/TRSRY.v1.sol` & `OlympusTreasury.sol`: `increaseWithdrawApproval` (`L40-53`), `decreaseWithdrawApproval` (`L56-67`),
      `withdrawReserves` (`L70-80`), `incurDebt` (`L107-120`), `repayDebt` (`L123-144`), `setDebt` (`L147-160`), `deactivate` (`L163-165`), `getReserveBalance` (`L177-179`)
    - `modules/MINTR/MINTR.v1.sol` & `OlympusMinter.sol`: `mintOhm` (`L34-47`), `burnOhm` (`L50-59`), `increaseMintApproval` (`L62-71`), `deactivate` (`L84-86`)
    - `deprecated/policies/Operator.sol`: `requestPermissions` (`L195-214`), `swap` (`L326-404`), `_regenerate` (`L630-691`), `getAmountOut` (`L873-899`), `fullCapacity` (`L902-916`)
  Composes raw `stepMarket` + `stepKernelGov` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.OlympusV3
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20
inductive PolicyId where | operator | custodian | roguePolicy | unpermissioned deriving DecidableEq, Repr, Inhabited
inductive UserId where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited
inductive ModPerm where
  | trsryWithdraw | trsryIncWithdraw | trsryIncurDebt | trsryRepayDebt | trsryDeactivate
  | mintrMint | mintrBurn | mintrIncMint | mintrDeactivate
  deriving DecidableEq, Repr, Inhabited
/-- Global Olympus V3 Bophades state (`Kernel.sol`, `OlympusTreasury.sol`, `OlympusMinter.sol`, `Operator.sol`). -/
structure OlympusV3World where
  kernelActivePolicy : PolicyId → Bool             -- `Kernel.isPolicyActive` (`Kernel.sol:240-242`)
  modulePerms        : PolicyId → ModPerm → Bool   -- `Kernel.modulePermissions` (`Kernel.sol:214`)
  trsryActive        : Bool                        -- `TRSRYv1.active` (`TRSRY.v1.sol:41`)
  trsryReserves      : Nat                         -- `token.balanceOf(address(TRSRY))`
  withdrawApproval   : PolicyId → Nat              -- `TRSRYv1.withdrawApproval` (`TRSRY.v1.sol:45`)
  debtApproval       : PolicyId → Nat              -- `TRSRYv1.debtApproval` (`TRSRY.v1.sol:49`)
  reserveDebt        : PolicyId → Nat              -- `TRSRYv1.reserveDebt` (`TRSRY.v1.sol:55`)
  totalDebt          : Nat                         -- `TRSRYv1.totalDebt` (`TRSRY.v1.sol:52`)
  mintrActive        : Bool                        -- `MINTRv1.active` (`MINTR.v1.sol:27`)
  mintApproval       : PolicyId → Nat              -- `MINTRv1.mintApproval` (`MINTR.v1.sol:31`)
  ohmTotalSupply     : Nat                         -- `OHM.totalSupply()`
  ohmBalance         : UserId → Nat                -- `OHM.balanceOf(u)`
  userReserves       : UserId → Nat                -- `reserve.balanceOf(u)`
  lowWallActive      : Bool                        -- `RANGE.active(false)` (`Operator.sol:336`)
  lowWallCap         : Nat                         -- `RANGE.capacity(false)` (`Operator.sol:350`)
  highWallActive     : Bool                        -- `RANGE.active(true)` (`Operator.sol:371`)
  highWallCap        : Nat                         -- `RANGE.capacity(true)` (`Operator.sol:385`)
  reserveToken       : TokenSpec                   -- Reserve ERC-20 token spec

def sumUser (f : UserId → Nat) : Nat := f .alice + f .bob + f .attacker
def sumPolicy (f : PolicyId → Nat) : Nat := f .operator + f .custodian + f .roguePolicy + f .unpermissioned
def updUser (f : UserId → Nat) (u : UserId) (v : Nat) : UserId → Nat := fun x => if x == u then v else f x
def updPol {α : Type} (f : PolicyId → α) (p : PolicyId) (v : α) : PolicyId → α := fun x => if x == p then v else f x
def getReserveBalance (s : OlympusV3World) : Nat := s.trsryReserves + s.totalDebt -- `OlympusTreasury.sol:177-179`

inductive MarketAction where
  | trsryWithdraw (p : PolicyId) (to : UserId) (amt : Nat) | trsryIncurDebt (p : PolicyId) (amt : Nat)
  | trsryRepayDebt (p debtor : PolicyId) (amt : Nat) | mintrMint (p : PolicyId) (to : UserId) (amt : Nat)
  | mintrBurn (p : PolicyId) (from_ : UserId) (amt : Nat) | operatorSwapLow (u : UserId) (ohmIn resOut : Nat)
  | operatorSwapHigh (u : UserId) (resIn ohmOut : Nat)
  deriving DecidableEq, Repr

inductive KernelGovAction where
  | activatePolicy (p : PolicyId) (perms : ModPerm → Bool) | deactivatePolicy (p : PolicyId)
  | increaseWithdrawApproval (caller target : PolicyId) (amt : Nat) | increaseMintApproval (caller target : PolicyId) (amt : Nat)
  | deactivateTrsry (caller : PolicyId) | deactivateMintr (caller : PolicyId)

/-- Subsystem A: raw TRSRY, MINTR & Operator RBS swaps (`OlympusTreasury.sol`, `OlympusMinter.sol`, `Operator.sol`). -/
def stepMarket (s : OlympusV3World) (act : MarketAction) : RuntimeResult OlympusV3World :=
  match act with
  | .trsryWithdraw p to amt =>
      if !s.modulePerms p .trsryWithdraw then .error (.Revert "Module_PolicyNotPermitted")
      else if !s.trsryActive then .error (.Revert "TRSRY_NotActive")
      else if amt > s.withdrawApproval p then .error (.Revert "TRSRY_UnderflowApproval")
      else if amt > s.trsryReserves then .error .InsufficientBalance
      else .ok { s with trsryReserves := s.trsryReserves - amt, withdrawApproval := updPol s.withdrawApproval p (s.withdrawApproval p - amt),
                        userReserves := updUser s.userReserves to (s.userReserves to + amt) }
  | .trsryIncurDebt p amt =>
      if !s.modulePerms p .trsryIncurDebt then .error (.Revert "Module_PolicyNotPermitted")
      else if !s.trsryActive then .error (.Revert "TRSRY_NotActive")
      else if amt > s.debtApproval p then .error (.Revert "TRSRY_UnderflowDebtApproval")
      else if amt > s.trsryReserves then .error .InsufficientBalance
      else .ok { s with trsryReserves := s.trsryReserves - amt, debtApproval := updPol s.debtApproval p (s.debtApproval p - amt),
                        reserveDebt := updPol s.reserveDebt p (s.reserveDebt p + amt), totalDebt := s.totalDebt + amt }
  | .trsryRepayDebt p debtor amt =>
      if !s.modulePerms p .trsryRepayDebt then .error (.Revert "Module_PolicyNotPermitted")
      else if s.reserveDebt debtor == 0 then .error (.Revert "TRSRY_NoDebtOutstanding")
      else
        let recvd := min (deliveredAmount s.reserveToken amt) amt
        if recvd > s.reserveDebt debtor then .error (.Revert "TRSRY_RepayExceedsDebt")
        else .ok { s with trsryReserves := s.trsryReserves + recvd,
                          reserveDebt := updPol s.reserveDebt debtor (s.reserveDebt debtor - recvd), totalDebt := s.totalDebt - recvd }
  | .mintrMint p to amt =>
      if !s.modulePerms p .mintrMint then .error (.Revert "Module_PolicyNotPermitted")
      else if !s.mintrActive then .error (.Revert "MINTR_NotActive")
      else if amt == 0 then .error (.Revert "MINTR_ZeroAmount")
      else if amt > s.mintApproval p then .error (.Revert "MINTR_NotApproved")
      else .ok { s with mintApproval := updPol s.mintApproval p (s.mintApproval p - amt),
                        ohmTotalSupply := s.ohmTotalSupply + amt, ohmBalance := updUser s.ohmBalance to (s.ohmBalance to + amt) }
  | .mintrBurn p from_ amt =>
      if !s.modulePerms p .mintrBurn then .error (.Revert "Module_PolicyNotPermitted")
      else if !s.mintrActive then .error (.Revert "MINTR_NotActive")
      else if amt == 0 then .error (.Revert "MINTR_ZeroAmount")
      else if amt > s.ohmBalance from_ then .error .InsufficientBalance
      else .ok { s with ohmTotalSupply := s.ohmTotalSupply - amt, ohmBalance := updUser s.ohmBalance from_ (s.ohmBalance from_ - amt) }
  | .operatorSwapLow u ohmIn resOut =>
      if !s.modulePerms .operator .mintrBurn || !s.modulePerms .operator .trsryWithdraw then .error (.Revert "Module_PolicyNotPermitted")
      else if !s.lowWallActive then .error (.Revert "Operator_WallDown")
      else if !s.mintrActive then .error (.Revert "MINTR_NotActive")
      else if !s.trsryActive then .error (.Revert "TRSRY_NotActive")
      else if ohmIn == 0 then .error (.Revert "MINTR_ZeroAmount")
      else if resOut > s.lowWallCap then .error (.Revert "Operator_InsufficientCapacity")
      else if resOut > s.withdrawApproval .operator then .error (.Revert "TRSRY_UnderflowApproval")
      else if resOut > s.trsryReserves || ohmIn > s.ohmBalance u then .error .InsufficientBalance
      else .ok { s with lowWallCap := s.lowWallCap - resOut, trsryReserves := s.trsryReserves - resOut,
                        withdrawApproval := updPol s.withdrawApproval .operator (s.withdrawApproval .operator - resOut),
                        ohmTotalSupply := s.ohmTotalSupply - ohmIn, ohmBalance := updUser s.ohmBalance u (s.ohmBalance u - ohmIn),
                        userReserves := updUser s.userReserves u (s.userReserves u + resOut) }
  | .operatorSwapHigh u resIn ohmOut =>
      if !s.modulePerms .operator .mintrMint then .error (.Revert "Module_PolicyNotPermitted")
      else if !s.highWallActive then .error (.Revert "Operator_WallDown")
      else if !s.mintrActive then .error (.Revert "MINTR_NotActive")
      else if ohmOut == 0 then .error (.Revert "MINTR_ZeroAmount")
      else if ohmOut > s.highWallCap then .error (.Revert "Operator_InsufficientCapacity")
      else if ohmOut > s.mintApproval .operator then .error (.Revert "MINTR_NotApproved")
      else if resIn > s.userReserves u then .error .InsufficientBalance
      else .ok { s with highWallCap := s.highWallCap - ohmOut, trsryReserves := s.trsryReserves + deliveredAmount s.reserveToken resIn,
                        mintApproval := updPol s.mintApproval .operator (s.mintApproval .operator - ohmOut),
                        ohmTotalSupply := s.ohmTotalSupply + ohmOut, ohmBalance := updUser s.ohmBalance u (s.ohmBalance u + ohmOut),
                        userReserves := updUser s.userReserves u (s.userReserves u - resIn) }

/-- Subsystem B: raw Kernel executor & approval/emergency-halt transitions (`Kernel.sol:247-350`, `TRSRY:40,163`, `MINTR:62,84`). -/
def stepKernelGov (s : OlympusV3World) (act : KernelGovAction) : RuntimeResult OlympusV3World :=
  match act with
  | .activatePolicy p perms =>
      if s.kernelActivePolicy p then .error (.Revert "Kernel_PolicyAlreadyActivated")
      else .ok { s with kernelActivePolicy := updPol s.kernelActivePolicy p true, modulePerms := updPol s.modulePerms p perms }
  | .deactivatePolicy p =>
      if !s.kernelActivePolicy p then .error (.Revert "Kernel_PolicyNotActivated")
      else .ok { s with kernelActivePolicy := updPol s.kernelActivePolicy p false, modulePerms := updPol s.modulePerms p (fun _ => false) }
  | .increaseWithdrawApproval caller target amt =>
      if !s.modulePerms caller .trsryIncWithdraw then .error (.Revert "Module_PolicyNotPermitted")
      else .ok { s with withdrawApproval := updPol s.withdrawApproval target (s.withdrawApproval target + amt) }
  | .increaseMintApproval caller target amt =>
      if !s.modulePerms caller .mintrIncMint then .error (.Revert "Module_PolicyNotPermitted")
      else .ok { s with mintApproval := updPol s.mintApproval target (s.mintApproval target + amt) }
  | .deactivateTrsry caller =>
      if !s.modulePerms caller .trsryDeactivate then .error (.Revert "Module_PolicyNotPermitted") else .ok { s with trsryActive := false }
  | .deactivateMintr caller =>
      if !s.modulePerms caller .mintrDeactivate then .error (.Revert "Module_PolicyNotPermitted") else .ok { s with mintrActive := false }

def OlympusV3GlobalInv (s : OlympusV3World) : Prop :=
  (∀ p m, s.modulePerms p m = true → s.kernelActivePolicy p = true) ∧
  s.ohmTotalSupply = sumUser s.ohmBalance ∧ s.totalDebt = sumPolicy s.reserveDebt ∧
  s.reserveToken.flags.feeBps = 0 ∧ s.reserveToken.flags.isRebasing = false

private theorem sumUser_upd (f : UserId → Nat) (u : UserId) (v : Nat) : sumUser (updUser f u v) + f u = sumUser f + v := by cases u <;> simp [sumUser, updUser] <;> omega
private theorem le_sumUser (f : UserId → Nat) (u : UserId) : f u ≤ sumUser f := by cases u <;> simp [sumUser] <;> omega
private theorem sumPolicy_upd (f : PolicyId → Nat) (p : PolicyId) (v : Nat) : sumPolicy (updPol f p v) + f p = sumPolicy f + v := by cases p <;> simp [sumPolicy, updPol] <;> omega
private theorem le_sumPolicy (f : PolicyId → Nat) (p : PolicyId) : f p ≤ sumPolicy f := by cases p <;> simp [sumPolicy] <;> omega
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepMarket_preserves_inv (s : OlympusV3World) (act : MarketAction) (s' : OlympusV3World)
    (hInv : OlympusV3GlobalInv s) (hStep : stepMarket s act = .ok s') : OlympusV3GlobalInv s' := by
  rcases hInv with ⟨hIso, hOhm, hDebt, hFee, hReb⟩
  cases act with
  | trsryWithdraw p to amt =>
      simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hIso, hOhm, hDebt, hFee, hReb⟩
  | trsryIncurDebt p amt =>
      simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hP := sumPolicy_upd s.reserveDebt p (s.reserveDebt p + amt); simp only [OlympusV3GlobalInv]; exact ⟨hIso, hOhm, by omega, hFee, hReb⟩
  | trsryRepayDebt p debtor amt =>
      simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; injection hStep with hEq; subst hEq
      have hP := sumPolicy_upd s.reserveDebt debtor (s.reserveDebt debtor - min (deliveredAmount s.reserveToken amt) amt)
      have hL := le_sumPolicy s.reserveDebt debtor; simp only [OlympusV3GlobalInv]; exact ⟨hIso, hOhm, by omega, hFee, hReb⟩
  | mintrMint p to amt =>
      simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumUser_upd s.ohmBalance to (s.ohmBalance to + amt); simp only [OlympusV3GlobalInv]; exact ⟨hIso, by omega, hDebt, hFee, hReb⟩
  | mintrBurn p from_ amt =>
      simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumUser_upd s.ohmBalance from_ (s.ohmBalance from_ - amt); have hL := le_sumUser s.ohmBalance from_
      simp only [OlympusV3GlobalInv]; exact ⟨hIso, by omega, hDebt, hFee, hReb⟩
  | operatorSwapLow u ohmIn resOut =>
      simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
      injection hStep with hEq; subst hEq; have hU := sumUser_upd s.ohmBalance u (s.ohmBalance u - ohmIn)
      have hL := le_sumUser s.ohmBalance u; have hB : ohmIn ≤ s.ohmBalance u := by simp at hLe; omega
      simp only [OlympusV3GlobalInv]; exact ⟨hIso, by omega, hDebt, hFee, hReb⟩
  | operatorSwapHigh u resIn ohmOut =>
      simp only [stepMarket] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU := sumUser_upd s.ohmBalance u (s.ohmBalance u + ohmOut); simp only [OlympusV3GlobalInv]; exact ⟨hIso, by omega, hDebt, hFee, hReb⟩

theorem stepKernelGov_preserves_inv (s : OlympusV3World) (act : KernelGovAction) (s' : OlympusV3World)
    (hInv : OlympusV3GlobalInv s) (hStep : stepKernelGov s act = .ok s') : OlympusV3GlobalInv s' := by
  rcases hInv with ⟨hIso, hOhm, hDebt, hFee, hReb⟩
  cases act with
  | activatePolicy p perms =>
      simp only [stepKernelGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨?_, hOhm, hDebt, hFee, hReb⟩
      intro q m hpm; by_cases hqp : q = p
      · subst hqp; simp [updPol]
      · have hne : (q == p) = false := beq_false_of_ne hqp; simp only [updPol, hne, Bool.false_eq_true, ↓reduceIte] at hpm ⊢; exact hIso q m hpm
  | deactivatePolicy p =>
      simp only [stepKernelGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      refine ⟨?_, hOhm, hDebt, hFee, hReb⟩
      intro q m hpm; by_cases hqp : q = p
      · subst hqp; simp [updPol] at hpm
      · have hne : (q == p) = false := beq_false_of_ne hqp; simp only [updPol, hne, Bool.false_eq_true, ↓reduceIte] at hpm ⊢; exact hIso q m hpm
  | increaseWithdrawApproval _ _ _ | increaseMintApproval _ _ _ | deactivateTrsry _ | deactivateMintr _ =>
      simp only [stepKernelGov] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      exact ⟨hIso, hOhm, hDebt, hFee, hReb⟩

def olympusV3System (init : OlympusV3World → Prop) : EvmSystem OlympusV3World (Action2 MarketAction KernelGovAction) :=
  compose2 init stepMarket stepKernelGov

/-- **Theorem 1 (Bophades Kernel Isolation, OHM Supply & TRSRY Debt Conservation — Wrapper-Free Inductive Composition)**: -/
theorem olympus_v3_kernel_trsry_mintr_inductive (init : OlympusV3World → Prop) (hInit : ∀ s, init s → OlympusV3GlobalInv s) :
    ∀ s, Reachable (olympusV3System init) s → OlympusV3GlobalInv s :=
  compose2_inductive_invariant init OlympusV3GlobalInv stepMarket stepKernelGov hInit stepMarket_preserves_inv stepKernelGov_preserves_inv

def operatorPerms : ModPerm → Bool | .trsryWithdraw | .trsryIncWithdraw | .mintrMint | .mintrBurn | .mintrIncMint => true | _ => false
def custodianPerms : ModPerm → Bool | .trsryDeactivate | .mintrDeactivate => true | _ => false

def witnessOlympusState : OlympusV3World :=
  { kernelActivePolicy := fun p => p == .operator || p == .custodian,
    modulePerms := fun p => match p with | .operator => operatorPerms | .custodian => custodianPerms | _ => fun _ => false,
    trsryActive := true, trsryReserves := 1000, withdrawApproval := fun p => if p == .operator then 200 else 0,
    debtApproval := fun _ => 0, reserveDebt := fun _ => 0, totalDebt := 0,
    mintrActive := true, mintApproval := fun p => if p == .operator then 200 else 0,
    ohmTotalSupply := 100, ohmBalance := fun u => if u == .alice then 100 else 0, userReserves := fun _ => 0,
    lowWallActive := true, lowWallCap := 200, highWallActive := true, highWallCap := 200,
    reserveToken := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Counterexample — Activated Rogue Policy Full Treasury Drain + Unbounded Mint + Emergency Halt DoS)**: -/
theorem counterexample_olympus_v3_policy_drain_mint_and_halt_seam :
    ∃ sAct sAppW sDrained sAppM sMinted sHalted,
      OlympusV3GlobalInv witnessOlympusState ∧
      stepMarket witnessOlympusState (.trsryWithdraw .unpermissioned .attacker 1) = .error (.Revert "Module_PolicyNotPermitted") ∧
      stepKernelGov witnessOlympusState (.activatePolicy .roguePolicy operatorPerms) = .ok sAct ∧
      stepKernelGov sAct (.increaseWithdrawApproval .roguePolicy .roguePolicy 1000) = .ok sAppW ∧
      stepMarket sAppW (.trsryWithdraw .roguePolicy .attacker 1000) = .ok sDrained ∧
      sDrained.trsryReserves = 0 ∧ sDrained.userReserves .attacker = 1000 ∧
      stepKernelGov sDrained (.increaseMintApproval .roguePolicy .roguePolicy 1000000) = .ok sAppM ∧
      stepMarket sAppM (.mintrMint .roguePolicy .attacker 1000000) = .ok sMinted ∧
      sMinted.ohmTotalSupply = 1000100 ∧
      stepKernelGov witnessOlympusState (.deactivateTrsry .custodian) = .ok sHalted ∧
      stepMarket sHalted (.operatorSwapLow .alice 10 10) = .error (.Revert "TRSRY_NotActive") := by
  refine ⟨_, _, _, _, _, _, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro p m h; cases p <;> cases m <;> simp [witnessOlympusState, operatorPerms, custodianPerms] at h ⊢

end Evm.Protocols.OlympusV3
