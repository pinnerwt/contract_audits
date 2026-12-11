/-
  Evm/Protocols/Benqi/Global.lean — Formal Verification of Benqi (`sAVAX` Liquid Staking + Lending)
  Sources (`/home/pgi/trading/audits/evm-next125/benqi/`):
    - `sAVAX/StakedAvax.sol` (:191-230, 346-423, 473-633, 710-822) & `StakedAvaxStorage.sol` (:6-69)
    - `lending/Chainlink/BenqiChainlinkOracle.sol` (:23-70) & `lending/QiToken.sol` (:271-320)
  Wrapper-free composition of `stepUser` and `stepAdmin` via `Evm.Runtime.compose2_inductive_invariant`.
-/

import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Benqi
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive BenqiAccount where | alice | bob | contract | lendingPool deriving DecidableEq, Repr, Inhabited
def BenqiAccount.toAddr : BenqiAccount → Address
  | .alice => addr 0xA11CE | .bob => addr 0xB0B | .contract => addr 0x2B2C | .lendingPool => addr 0x5C04
def WAD : Nat := 10 ^ 18
/-- Canonical `sAVAX` ERC-20 token profile (`StakedAvax.sol:14-20`: upgradeable + pausable). -/
def specSAvax : TokenSpec := { tokenAddr := addr 0x2B2C, flags := { isUpgradeable := true, hasBlacklist := true } }

structure UnlockReq where
  startedAt : Nat
  shareAmount : Nat
  deriving DecidableEq, Repr

/-- Multi-account Benqi `StakedAvax` state (`StakedAvaxStorage.sol:24-68`). -/
structure BenqiWorld where
  totalPooledAvax    : Nat
  totalShares        : Nat
  totalPooledAvaxCap : Nat
  cooldownPeriod     : Nat
  redeemPeriod       : Nat
  paused             : Bool
  mintingPaused      : Bool
  shares             : BenqiAccount → Nat
  sharesInCustody    : BenqiAccount → Nat
  pendingUnlock      : BenqiAccount → Option UnlockReq
  lastExchangeRate   : Nat

def updNat (f : BenqiAccount → Nat) (a : BenqiAccount) (v : Nat) : BenqiAccount → Nat := fun x => if x == a then v else f x
def updOpt (f : BenqiAccount → Option UnlockReq) (a : BenqiAccount) (v : Option UnlockReq) :
    BenqiAccount → Option UnlockReq := fun x => if x == a then v else f x
def sumAccts (f : BenqiAccount → Nat) : Nat := f .alice + f .bob + f .contract + f .lendingPool
def sumCustody (f : BenqiAccount → Nat) : Nat := f .alice + f .bob + f .lendingPool

/-! ### Verbatim `StakedAvax.sol` Math & Window Predicates (`:191-211, 554-573`) -/
def getSharesByPooledAvax (pooled totShares avaxAmt : Nat) : Nat := if pooled == 0 then 0 else (avaxAmt * totShares) / pooled
def getPooledAvaxByShares (pooled totShares shAmt : Nat) : Nat := if totShares == 0 then 0 else (shAmt * pooled) / totShares
def isWithinCooldown (req : UnlockReq) (cooldown now : Nat) : Bool := decide (req.startedAt + cooldown ≥ now)
def isWithinRedemption (req : UnlockReq) (cooldown redeem now : Nat) : Bool :=
  !(isWithinCooldown req cooldown now) && decide (req.startedAt + cooldown + redeem ≥ now)
def isExpired (req : UnlockReq) (cooldown redeem now : Nat) : Bool := decide (req.startedAt + cooldown + redeem < now)

/-! ### Raw Subsystems (Zero Wrapper Guards) -/
inductive UserAction where
  | submit (user : BenqiAccount) (deposit : Nat)
  | transfer (from_ to : BenqiAccount) (amount : Nat)
  | requestUnlock (user : BenqiAccount) (shareAmount now : Nat)
  | cancelUnlock (user : BenqiAccount) (now : Nat)
  | redeem (user : BenqiAccount) (exchangeRate now : Nat)
  | redeemOverdue (user : BenqiAccount) (now : Nat)
  deriving DecidableEq, Repr

inductive AdminAction where
  | accrueRewards (amount : Nat)
  | setCooldownPeriod (newCooldown : Nat)
  | setRedeemPeriod (newRedeem : Nat)
  | setPaused (p : Bool)
  | setMintingPaused (p : Bool)
  deriving DecidableEq, Repr

/-- Shared custody release for `_cancelUnlockRequest` (`:595-596`) and `redeemOverdueShares` (`:387-392`). -/
def releaseCustody (s : BenqiWorld) (user : BenqiAccount) (req : UnlockReq) : RuntimeResult BenqiWorld :=
  if req.shareAmount > s.sharesInCustody user then .error (.Revert "CustodyUnderflow")
  else if req.shareAmount > s.shares .contract then .error (.Revert "ContractSharesUnderflow")
  else let sh1 := updNat s.shares .contract (s.shares .contract - req.shareAmount)
       .ok { s with shares := updNat sh1 user (sh1 user + req.shareAmount)
                    sharesInCustody := updNat s.sharesInCustody user (s.sharesInCustody user - req.shareAmount)
                    pendingUnlock := updOpt s.pendingUnlock user none }

/-- Raw user transitions verbatim from `StakedAvax.sol:217-230, 379-419, 473-633`. -/
def stepUser (s : BenqiWorld) (act : UserAction) : RuntimeResult BenqiWorld :=
  match act with
  | .submit user deposit => -- `StakedAvax.sol:401-419, 505-521`
      if s.paused then .error (.Revert "Pausable: paused")
      else if s.mintingPaused then .error (.Revert "Minting paused")
      else if user == .contract then .error (.Revert "ExternalCallerOnly")
      else if deposit == 0 then .error (.Revert "ZERO_DEPOSIT")
      else
        let raw := getSharesByPooledAvax s.totalPooledAvax s.totalShares deposit
        if s.totalPooledAvax != 0 && raw == 0 then .error (.Revert "Invalid share count")
        else
          let sh := if raw == 0 then deposit else raw
          if s.totalPooledAvax + getPooledAvaxByShares s.totalPooledAvax s.totalShares sh > s.totalPooledAvaxCap then .error (.Revert "TOTAL_POOLED_AVAX_CAP_EXCEEDED")
          else .ok { s with totalPooledAvax := s.totalPooledAvax + deposit, totalShares := s.totalShares + sh, shares := updNat s.shares user (s.shares user + sh) }
  | .transfer from_ to amount => -- `StakedAvax.sol:129-133, 473-492`
      if s.paused then .error (.Revert "Pausable: paused")
      else if from_ == .contract then .error (.Revert "ExternalCallerOnly")
      else if from_ == to then .error (.Revert "TRANSFER_TO_SELF")
      else if amount == 0 then .error (.Revert "TRANSFER_ZERO_VALUE")
      else if amount > s.shares from_ then .error (.Revert "TRANSFER_AMOUNT_EXCEEDS_BALANCE")
      else let sh1 := updNat s.shares from_ (s.shares from_ - amount); .ok { s with shares := updNat sh1 to (sh1 to + amount) }
  | .requestUnlock user shareAmount now => -- `StakedAvax.sol:217-230`
      if s.paused then .error (.Revert "Pausable: paused")
      else if user == .contract then .error (.Revert "ExternalCallerOnly")
      else if shareAmount == 0 then .error (.Revert "Invalid unlock amount")
      else if shareAmount > s.shares user then .error (.Revert "Unlock amount too large")
      else if (s.pendingUnlock user).isSome then .error (.Revert "ExistingUnlockSlot")
      else let sh1 := updNat s.shares user (s.shares user - shareAmount)
           .ok { s with shares := updNat sh1 .contract (sh1 .contract + shareAmount), sharesInCustody := updNat s.sharesInCustody user (s.sharesInCustody user + shareAmount), pendingUnlock := updOpt s.pendingUnlock user (some ⟨now, shareAmount⟩) }
  | .cancelUnlock user now => -- `StakedAvax.sol:579-599`
      if s.paused then .error (.Revert "Pausable: paused") else if user == .contract then .error (.Revert "ExternalCallerOnly")
      else match s.pendingUnlock user with
      | none => .error (.Revert "Invalid index")
      | some req => if isExpired req s.cooldownPeriod s.redeemPeriod now then .error (.Revert "Unlock request is expired") else releaseCustody s user req
  | .redeem user exchangeRate now => -- `StakedAvax.sol:605-633`
      if s.paused then .error (.Revert "Pausable: paused") else if user == .contract then .error (.Revert "ExternalCallerOnly")
      else match s.pendingUnlock user with
      | none => .error (.Revert "Invalid unlock request index")
      | some req =>
          if !(isWithinRedemption req s.cooldownPeriod s.redeemPeriod now) then .error (.Revert "Unlock request is not redeemable")
          else
            let avaxAmt := (exchangeRate * req.shareAmount) / WAD
            if avaxAmt < req.shareAmount then .error (.Revert "Invalid exchange rate")
            else if avaxAmt > s.totalPooledAvax then .error (.Revert "PoolUnderflow")
            else if req.shareAmount > s.sharesInCustody user then .error (.Revert "CustodyUnderflow")
            else if req.shareAmount > s.shares .contract then .error (.Revert "ContractSharesUnderflow")
            else .ok { s with totalPooledAvax := s.totalPooledAvax - avaxAmt, totalShares := s.totalShares - req.shareAmount, shares := updNat s.shares .contract (s.shares .contract - req.shareAmount), sharesInCustody := updNat s.sharesInCustody user (s.sharesInCustody user - req.shareAmount), pendingUnlock := updOpt s.pendingUnlock user none }
  | .redeemOverdue user now => -- `StakedAvax.sol:379-395`
      if s.paused then .error (.Revert "Pausable: paused") else if user == .contract then .error (.Revert "ExternalCallerOnly")
      else match s.pendingUnlock user with
      | none => .error (.Revert "Invalid unlock index")
      | some req => if !(isExpired req s.cooldownPeriod s.redeemPeriod now) then .error (.Revert "Unlock request is not expired") else releaseCustody s user req

/-- Raw admin transitions verbatim from `StakedAvax.sol:710-822` (no reward-rate or period bounds). -/
def stepAdmin (s : BenqiWorld) (act : AdminAction) : RuntimeResult BenqiWorld :=
  match act with
  | .accrueRewards amount =>
      let p := s.totalPooledAvax + amount
      .ok { s with totalPooledAvax := p, lastExchangeRate := getPooledAvaxByShares p s.totalShares WAD }
  | .setCooldownPeriod c => .ok { s with cooldownPeriod := c }
  | .setRedeemPeriod r   => .ok { s with redeemPeriod := r }
  | .setPaused p         => .ok { s with paused := p }
  | .setMintingPaused p  => .ok { s with mintingPaused := p }

/-! ### Global Invariant & Wrapper-Free Composition -/
def BenqiGlobalInv (s : BenqiWorld) : Prop :=
  sumAccts s.shares = s.totalShares ∧ sumCustody s.sharesInCustody ≤ s.shares .contract
def benqiSystem (init : BenqiWorld → Prop) : EvmSystem BenqiWorld (Action2 UserAction AdminAction) :=
  compose2 init stepUser stepAdmin

private theorem sum_upd_add (f : BenqiAccount → Nat) (a : BenqiAccount) (d : Nat) :
    sumAccts (updNat f a (f a + d)) = sumAccts f + d := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem sum_upd_sub (f : BenqiAccount → Nat) (a : BenqiAccount) (d : Nat) (h : d ≤ f a) :
    sumAccts (updNat f a (f a - d)) + d = sumAccts f := by cases a <;> simp [sumAccts, updNat] <;> omega
private theorem sum_upd_tr (f : BenqiAccount → Nat) (a b : BenqiAccount) (d : Nat) (hNe : a ≠ b) (hLe : d ≤ f a) :
    sumAccts (updNat (updNat f a (f a - d)) b (updNat f a (f a - d) b + d)) = sumAccts f := by
  cases a <;> cases b <;> simp_all [sumAccts, updNat] <;> omega
private theorem cust_add (f : BenqiAccount → Nat) (u : BenqiAccount) (d : Nat) (hNe : u ≠ .contract) :
    sumCustody (updNat f u (f u + d)) = sumCustody f + d := by cases u <;> simp_all [sumCustody, updNat] <;> omega
private theorem cust_sub (f : BenqiAccount → Nat) (u : BenqiAccount) (d : Nat) (hNe : u ≠ .contract) (hLe : d ≤ f u) :
    sumCustody (updNat f u (f u - d)) + d = sumCustody f := by cases u <;> simp_all [sumCustody, updNat] <;> omega

private theorem releaseCustody_preserves_inv (s s' : BenqiWorld) (user : BenqiAccount) (req : UnlockReq)
    (hU : user ≠ .contract) (hInv : BenqiGlobalInv s) (hStep : releaseCustody s user req = .ok s') : BenqiGlobalInv s' := by
  rcases hInv with ⟨hSum, hCust⟩; simp only [releaseCustody] at hStep
  rcases ite_err_eq_ok hStep with ⟨hL1, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hL2, hStep⟩
  injection hStep with hEq; subst hEq
  have hT := sum_upd_tr s.shares .contract user req.shareAmount hU.symm (by omega)
  have hCS := cust_sub s.sharesInCustody user req.shareAmount hU (by omega)
  exact ⟨by dsimp; exact hT.trans hSum, by cases user <;> simp_all [updNat] <;> omega⟩

theorem stepUser_preserves_inv (s : BenqiWorld) (act : UserAction) (s' : BenqiWorld)
    (hInv : BenqiGlobalInv s) (hStep : stepUser s act = .ok s') : BenqiGlobalInv s' := by
  rcases hInv with ⟨hSum, hCust⟩
  cases act with
  | submit user deposit =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hAdd := sum_upd_add s.shares user (if getSharesByPooledAvax s.totalPooledAvax s.totalShares deposit == 0 then deposit else getSharesByPooledAvax s.totalPooledAvax s.totalShares deposit)
      exact ⟨by dsimp; omega, by cases user <;> simp_all [updNat]⟩
  | transfer from_ to amount =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNeC, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hNeT, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩; injection hStep with hEq; subst hEq
      have hT := sum_upd_tr s.shares from_ to amount (by intro h; subst h; exact hNeT (beq_self_eq_true _)) (by omega)
      exact ⟨by dsimp; exact hT.trans hSum, by cases from_ <;> cases to <;> simp_all [updNat] <;> omega⟩
  | requestUnlock user shareAmount now =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
      have hU : user ≠ .contract := by intro h; subst h; exact hNe rfl
      have hT := sum_upd_tr s.shares user .contract shareAmount hU (by omega)
      have hCA := cust_add s.sharesInCustody user shareAmount hU
      exact ⟨by dsimp; exact hT.trans hSum, by cases user <;> simp_all [updNat] <;> omega⟩
  | cancelUnlock user now =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩
      cases hP : s.pendingUnlock user with | none => simp [hP] at hStep | some req =>
      simp only [hP] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      exact releaseCustody_preserves_inv s s' user req (by intro h; subst h; exact hNe rfl) ⟨hSum, hCust⟩ hStep
  | redeem user exchangeRate now =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩
      cases hP : s.pendingUnlock user with | none => simp [hP] at hStep | some req =>
      simp only [hP] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hL1, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hL2, hStep⟩; injection hStep with hEq; subst hEq
      have hU : user ≠ .contract := by intro h; subst h; exact hNe rfl
      have hSub := sum_upd_sub s.shares .contract req.shareAmount (by omega)
      have hCS := cust_sub s.sharesInCustody user req.shareAmount hU (by omega)
      exact ⟨by dsimp; omega, by dsimp [updNat]; omega⟩
  | redeemOverdue user now =>
      simp only [stepUser] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hNe, hStep⟩
      cases hP : s.pendingUnlock user with | none => simp [hP] at hStep | some req =>
      simp only [hP] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      exact releaseCustody_preserves_inv s s' user req (by intro h; subst h; exact hNe rfl) ⟨hSum, hCust⟩ hStep

theorem stepAdmin_preserves_inv (s : BenqiWorld) (act : AdminAction) (s' : BenqiWorld)
    (hInv : BenqiGlobalInv s) (hStep : stepAdmin s act = .ok s') : BenqiGlobalInv s' := by
  cases act <;> simp only [stepAdmin] at hStep <;> injection hStep with hEq <;> subst hEq <;> exact hInv

/-- **Benqi sAVAX Share & Custody Conservation Theorem**. -/
theorem benqi_share_and_custody_conservation_inductive (init : BenqiWorld → Prop)
    (hInit : ∀ s, init s → BenqiGlobalInv s) : ∀ s, Reachable (benqiSystem init) s → BenqiGlobalInv s :=
  compose2_inductive_invariant init BenqiGlobalInv stepUser stepAdmin hInit stepUser_preserves_inv stepAdmin_preserves_inv

/-! ### Machine-Checked Counterexample Theorems (Real `StakedAvax.sol` Seams) -/
def witnessBenqiState : BenqiWorld := {
  totalPooledAvax := 100, totalShares := 100, totalPooledAvaxCap := 1000000000
  cooldownPeriod := 100, redeemPeriod := 50, paused := false, mintingPaused := false
  shares := fun a => if a == .alice then 50 else if a == .contract then 50 else 0
  sharesInCustody := fun a => if a == .alice then 50 else 0
  pendingUnlock := fun a => if a == .alice then some ⟨100, 50⟩ else none
  lastExchangeRate := WAD }

theorem witnessBenqiState_valid : BenqiGlobalInv witnessBenqiState := ⟨by decide, by decide⟩

/-- **Counterexample 1 — Uncapped `accrueRewards` + Zero-Virtual-Shares Deposit DoS** (`StakedAvax.sol:191-200, 710-720`). -/
theorem counterexample_benqi_uncapped_rewards_zero_virtual_shares_dos :
    ∃ s1, stepAdmin witnessBenqiState (.accrueRewards 999900) = .ok s1 ∧
      BenqiGlobalInv s1 ∧ stepUser s1 (.submit .bob 5000) = .error (.Revert "Invalid share count") :=
  ⟨{ witnessBenqiState with totalPooledAvax := 1000000, lastExchangeRate := getPooledAvaxByShares 1000000 100 WAD },
   rfl, ⟨by decide, by decide⟩, rfl⟩

/-- **Counterexample 2 — Retroactive `setRedeemPeriod` Unlock-Window Expiry DoS** (`StakedAvax.sol:554-584, 605-610, 762-769`). -/
theorem counterexample_benqi_retroactive_redeem_window_expiry_dos :
    ∃ s1, isWithinRedemption ⟨100, 50⟩ witnessBenqiState.cooldownPeriod witnessBenqiState.redeemPeriod 220 = true ∧
      stepAdmin witnessBenqiState (.setRedeemPeriod 10) = .ok s1 ∧ BenqiGlobalInv s1 ∧
      stepUser s1 (.redeem .alice WAD 220) = .error (.Revert "Unlock request is not redeemable") ∧
      stepUser s1 (.cancelUnlock .alice 220) = .error (.Revert "Unlock request is expired") :=
  ⟨{ witnessBenqiState with redeemPeriod := 10 }, by decide, rfl, ⟨by decide, by decide⟩, rfl, rfl⟩

end Evm.Protocols.Benqi
