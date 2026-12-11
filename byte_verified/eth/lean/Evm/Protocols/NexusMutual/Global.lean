/-
  Evm/Protocols/NexusMutual/Global.lean — Formal Verification of Nexus Mutual
  (DefiLlama #52 EVM protocol — `Pool.sol` + `Ramm.sol` + `Cover.sol`)
  Audited Solidity (`/home/pgi/trading/audits/evm-next65/nexus/contracts/modules/`):
    - `capital/Pool.sol`: `getPoolValueInEth` (`L70-112`), `transferAssetToSwapOperator` (`L217-245`),
      `sendPayout` (`L255-279`, no MCR floor check), `sendEth` (`L287-290`), `_updateMCR`/`calculateCurrentMCR` (`L358-419`).
    - `capital/Ramm.sol`: `slot0`/`slot1` (`L22-33`), `swap` (`L106-151`), `swapEthForNxm` (`L156-218`),
      `swapNxmForEth` (`L223-287`, `NoSwapsInBufferZone` MCR check `L256-258`), `calculateInjected` (`L330-350`),
      `calculateNxm` (`L371-409`, `PRICE_BUFFER = 100/10000`), `getSpotPrices`/`getBookValue` (`L438-466`).
    - `cover/Cover.sol`: `buyCover` (`L122-147`), `_retrievePayment` (`L481-563`), `burnStake` (`L613-653`).
  Composes raw `stepRamm` + `stepClaims` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.NexusMutual
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive NexusAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited

def WAD : Nat := 10 ^ 18
def PRICE_BUFFER : Nat := 100                  -- `Ramm.sol:45` (1% below/above book value)
def PRICE_BUFFER_DENOMINATOR : Nat := 10_000   -- `Ramm.sol:46`
def TARGET_LIQUIDITY : Nat := 5_000 * WAD      -- `Ramm.sol:51`
def MAX_MCR_ADJUSTMENT : Nat := 100            -- `Pool.sol:47` (1% max MCR step)
def BASIS_PRECISION : Nat := 10_000            -- `Pool.sol:49`

/-- Global Nexus Mutual Capital Pool + RAMM + Cover/Claims state. -/
structure NexusWorld where
  poolEth            : Nat                  -- `Pool.getPoolValueInEth()` (`Pool.sol:70-112`)
  mcrEth             : Nat                  -- `Pool.getMCR()` (`Pool.sol:417-419`)
  nxmSupply          : Nat                  -- `tokenController.totalSupply()` (`Ramm.sol:126`)
  rammEthReserve     : Nat                  -- `Ramm.slot1.ethReserve` (`Ramm.sol:76`)
  rammNxmReserve     : Nat                  -- `Ramm.slot0.nxmReserveB` (sell-side, `Ramm.sol:75`)
  rammNxmReserveA    : Nat                  -- `Ramm.slot0.nxmReserveA` (buy-side, `Ramm.sol:74`)
  rammBudget         : Nat                  -- `Ramm.slot1.budget` (`Ramm.sol:77`)
  claimPendingPayout : Nat                  -- Approved claim payouts queued for `Pool.sendPayout`
  totalActiveCover   : Nat                  -- `Cover.totalActiveCoverInAsset(0)` (`Cover.sol:715`)
  totalEthDeposited  : Nat                  -- Cumulative ETH received by `Pool` (capital + premiums + swaps)
  totalEthPaidOut    : Nat                  -- Cumulative ETH disbursed via `Pool.sendEth` + `Pool.sendPayout`
  paused             : Bool                 -- `PAUSE_RAMM` / `PAUSE_GLOBAL` (`Ramm.sol:110`, `Pool.sol:220`)
  userNxm            : NexusAccount → Nat   -- Multi-account NXM balances (`NXMToken`)
  poolAsset          : TokenSpec            -- Primary capital pool asset (ETH / WETH)

def sumAcc (f : NexusAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : NexusAccount → Nat) (a : NexusAccount) (v : Nat) : NexusAccount → Nat := fun x => if x == a then v else f x

/-- `Ramm.getBookValue()` (`Ramm.sol:462-466`) & sell-side `spotPriceB` (`Ramm.sol:454`). -/
def bookValue (s : NexusWorld) : Nat := if s.nxmSupply == 0 then 0 else (WAD * s.poolEth) / s.nxmSupply
def rammSpotPriceB (s : NexusWorld) : Nat := if s.rammNxmReserve == 0 then 0 else (WAD * s.rammEthReserve) / s.rammNxmReserve

inductive RammAction where
  | swapEthForNxm (caller : NexusAccount) (ethIn minNxmOut : Nat)
  | swapNxmForEth (caller : NexusAccount) (nxmIn minEthOut : Nat)
  | transferNxm   (sender recipient : NexusAccount) (amount : Nat)
  deriving DecidableEq, Repr

inductive ClaimsAction where
  | buyCoverEth  (premium coverAmount : Nat)
  | approveClaim (payout : Nat)
  | sendPayout   (payout : Nat)
  | updateMcr    (newMcr : Nat)
  deriving DecidableEq, Repr

/-- Subsystem A: Raw RAMM swaps & NXM transfers (`Ramm.sol:106-287`, zero wrapper guards). -/
def stepRamm (s : NexusWorld) (act : RammAction) : RuntimeResult NexusWorld :=
  match act with
  | .swapEthForNxm caller ethIn minNxmOut =>
      if s.paused then .error (.Revert "PAUSE_RAMM")
      else if ethIn == 0 then .error (.Revert "OneInputRequired")
      else if s.rammEthReserve == 0 || s.rammNxmReserveA == 0 then .error (.Revert "EmptyReserve")
      else
        let k := s.rammEthReserve * s.rammNxmReserveA
        let newEth := s.rammEthReserve + ethIn
        let newNxmA := k / newEth
        let newNxmB := (s.rammNxmReserve * newEth) / s.rammEthReserve
        let nxmOut := s.rammNxmReserveA - newNxmA
        if nxmOut < minNxmOut then .error (.Revert "InsufficientAmountOut")
        else .ok { s with
          poolEth := s.poolEth + ethIn, totalEthDeposited := s.totalEthDeposited + ethIn
          nxmSupply := s.nxmSupply + nxmOut, rammEthReserve := newEth
          rammNxmReserveA := newNxmA, rammNxmReserve := newNxmB
          userNxm := updAcc s.userNxm caller (s.userNxm caller + nxmOut) }
  | .swapNxmForEth caller nxmIn minEthOut =>
      if s.paused then .error (.Revert "PAUSE_RAMM")
      else if nxmIn == 0 then .error (.Revert "OneInputRequired")
      else if nxmIn > s.userNxm caller then .error .InsufficientBalance
      else if s.rammEthReserve == 0 || s.rammNxmReserve == 0 then .error (.Revert "EmptyReserve")
      else
        let k := s.rammEthReserve * s.rammNxmReserve
        let newNxmB := s.rammNxmReserve + nxmIn
        let newEth := k / newNxmB
        let newNxmA := (s.rammNxmReserveA * newEth) / s.rammEthReserve
        let ethOut := s.rammEthReserve - newEth
        if ethOut < minEthOut then .error (.Revert "InsufficientAmountOut")
        -- Verbatim MCR buffer-zone floor check (`Ramm.sol:256-258`)
        else if s.poolEth < ethOut || s.poolEth - ethOut < s.mcrEth then .error (.Revert "NoSwapsInBufferZone")
        else .ok { s with
          poolEth := s.poolEth - ethOut, totalEthPaidOut := s.totalEthPaidOut + ethOut
          nxmSupply := s.nxmSupply - nxmIn, rammEthReserve := newEth
          rammNxmReserveA := newNxmA, rammNxmReserve := newNxmB
          userNxm := updAcc s.userNxm caller (s.userNxm caller - nxmIn) }
  | .transferNxm sender recipient amount =>
      if amount > s.userNxm sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else .ok { s with userNxm := updAcc (updAcc s.userNxm sender (s.userNxm sender - amount)) recipient (s.userNxm recipient + amount) }

/-- Subsystem B: Raw Cover premiums, Claims payouts & MCR updates (`Cover.sol:515-526`, `Pool.sol:255-279, 358-409`). -/
def stepClaims (s : NexusWorld) (act : ClaimsAction) : RuntimeResult NexusWorld :=
  match act with
  | .buyCoverEth premium coverAmount =>
      if premium == 0 then .error (.Revert "ZeroPremium")
      else .ok { s with poolEth := s.poolEth + premium, totalEthDeposited := s.totalEthDeposited + premium,
                        totalActiveCover := s.totalActiveCover + coverAmount }
  | .approveClaim payout =>
      if payout == 0 then .error (.Revert "ZeroPayout")
      else .ok { s with claimPendingPayout := s.claimPendingPayout + payout }
  | .sendPayout payout =>
      -- `Pool.sol:255-279`: executes ETH payout without checking `poolEth - payout >= mcrEth`!
      if payout == 0 then .error (.Revert "ZeroPayout")
      else if payout > s.claimPendingPayout then .error (.Revert "ExceedsPendingClaim")
      else if payout > s.poolEth then .error (.Revert "EthTransferFailed")
      else .ok { s with poolEth := s.poolEth - payout, totalEthPaidOut := s.totalEthPaidOut + payout,
                        claimPendingPayout := s.claimPendingPayout - payout }
  | .updateMcr newMcr => .ok { s with mcrEth := newMcr }

/-- Mutual Capital Pool Conservation & NXM Supply Solvency Invariant. -/
def NexusGlobalInv (s : NexusWorld) : Prop :=
  s.nxmSupply = sumAcc s.userNxm ∧ s.poolEth + s.totalEthPaidOut = s.totalEthDeposited

private theorem sumAcc_updAcc (f : NexusAccount → Nat) (a : NexusAccount) (v : Nat) :
    sumAcc (updAcc f a v) + f a = sumAcc f + v := by cases a <;> simp [sumAcc, updAcc] <;> omega

private theorem sumAcc_sub_add (f : NexusAccount → Nat) (a b : NexusAccount) (amt : Nat)
    (hle : amt ≤ f a) (hne : a ≠ b) :
    sumAcc (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumAcc f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumAcc, updAcc]; omega)

theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

theorem stepRamm_preserves_inv (s : NexusWorld) (act : RammAction) (s' : NexusWorld)
    (hInv : NexusGlobalInv s) (hStep : stepRamm s act = .ok s') : NexusGlobalInv s' := by
  rcases hInv with ⟨hSup, hPool⟩
  cases act with
  | swapEthForNxm caller ethIn minNxmOut =>
      simp only [stepRamm] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userNxm caller
        (s.userNxm caller + (s.rammNxmReserveA - s.rammEthReserve * s.rammNxmReserveA / (s.rammEthReserve + ethIn)))
      simp only [NexusGlobalInv]; exact ⟨by omega, by omega⟩
  | swapNxmForEth caller nxmIn minEthOut =>
      simp only [stepRamm] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hMcr, hStep⟩
      injection hStep with hEq; subst hEq
      have hU := sumAcc_updAcc s.userNxm caller (s.userNxm caller - nxmIn)
      have hEthLe : s.rammEthReserve - s.rammEthReserve * s.rammNxmReserve / (s.rammNxmReserve + nxmIn) ≤ s.poolEth := by
        have hNotLt : ¬ (s.poolEth < s.rammEthReserve - s.rammEthReserve * s.rammNxmReserve / (s.rammNxmReserve + nxmIn)) := by
          intro hLt; exact hMcr (by simp [hLt])
        omega
      simp only [NexusGlobalInv]; exact ⟨by omega, by omega⟩
  | transferNxm sender recipient amount =>
      simp only [stepRamm] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hPool⟩
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hS := sumAcc_sub_add s.userNxm sender recipient amount (by omega) hEqAcc
        simp only [NexusGlobalInv]; exact ⟨by omega, hPool⟩

theorem stepClaims_preserves_inv (s : NexusWorld) (act : ClaimsAction) (s' : NexusWorld)
    (hInv : NexusGlobalInv s) (hStep : stepClaims s act = .ok s') : NexusGlobalInv s' := by
  rcases hInv with ⟨hSup, hPool⟩
  cases act with
  | buyCoverEth premium coverAmount =>
      simp only [stepClaims] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; simp only [NexusGlobalInv]; exact ⟨hSup, by omega⟩
  | approveClaim payout =>
      simp only [stepClaims] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; exact ⟨hSup, hPool⟩
  | sendPayout payout =>
      simp only [stepClaims] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      injection hStep with hEq; subst hEq; simp only [NexusGlobalInv]; exact ⟨hSup, by omega⟩
  | updateMcr newMcr =>
      simp only [stepClaims] at hStep; injection hStep with hEq; subst hEq; exact ⟨hSup, hPool⟩

def nexusSystem (init : NexusWorld → Prop) : EvmSystem NexusWorld (Action2 RammAction ClaimsAction) :=
  compose2 init stepRamm stepClaims

/-- **Theorem 1 (Mutual Capital Pool Conservation — Wrapper-Free Inductive Composition)**:
    Under arbitrary interleaving of `stepRamm` and `stepClaims`, NXM supply equals the sum
    of all member balances and `poolEth + totalEthPaidOut = totalEthDeposited`. -/
theorem nexus_pool_solvency_inductive (init : NexusWorld → Prop) (hInit : ∀ s, init s → NexusGlobalInv s) :
    ∀ s, Reachable (nexusSystem init) s → NexusGlobalInv s :=
  compose2_inductive_invariant init NexusGlobalInv stepRamm stepClaims
    hInit stepRamm_preserves_inv stepClaims_preserves_inv

/-- Concrete witness: 12,000 ETH pool (`mcrEth = 10,000 ETH`), 100,000 NXM held by Alice
    (`bookValue = 0.12 ETH`), RAMM sell price `0.10 ETH` (book-value discount), 2,500 ETH pending claim. -/
def witnessNexusState : NexusWorld :=
  { poolEth := 12_000 * WAD, mcrEth := 10_000 * WAD, nxmSupply := 100_000 * WAD
    rammEthReserve := 5_000 * WAD, rammNxmReserve := 50_000 * WAD, rammNxmReserveA := 40_000 * WAD
    rammBudget := 0, claimPendingPayout := 2_500 * WAD, totalActiveCover := 48_000 * WAD
    totalEthDeposited := 12_000 * WAD, totalEthPaidOut := 0, paused := false
    userNxm := fun u => if u == .alice then 100_000 * WAD else 0
    poolAsset := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Counterexample — RAMM Book-Value Discount & MCR Floor Redemption Block Seam)**:
    1. Even above MCR, RAMM sell price (`0.10 ETH`) trades at a strict discount to book value (`0.12 ETH`).
    2. A major claim payout (`Pool.sendPayout` of `2,500 ETH`, `Pool.sol:255-279`) draws `poolEth` to
       `9,500 ETH < mcrEth = 10,000 ETH` while preserving `NexusGlobalInv`.
    3. Subsequent NXM redemption via `Ramm.swapNxmForEth` (`Ramm.sol:256-258`) reverts with
       `NoSwapsInBufferZone` despite `9,500 ETH` remaining in the pool. -/
theorem counterexample_nexus_mcr_claim_redemption_seam :
    ∃ sPostClaim,
      NexusGlobalInv witnessNexusState ∧
      rammSpotPriceB witnessNexusState < bookValue witnessNexusState ∧
      stepClaims witnessNexusState (.sendPayout (2_500 * WAD)) = .ok sPostClaim ∧
      NexusGlobalInv sPostClaim ∧
      sPostClaim.poolEth = 9_500 * WAD ∧
      sPostClaim.poolEth < sPostClaim.mcrEth ∧
      stepRamm sPostClaim (.swapNxmForEth .alice (1_000 * WAD) 0) =
        .error (.Revert "NoSwapsInBufferZone") := by
  refine ⟨{ witnessNexusState with
      poolEth := 9_500 * WAD, totalEthPaidOut := 2_500 * WAD, claimPendingPayout := 0 },
    ⟨by decide, by decide⟩, by decide, rfl, ⟨by decide, by decide⟩,
    by decide, by decide, rfl⟩

end Evm.Protocols.NexusMutual
