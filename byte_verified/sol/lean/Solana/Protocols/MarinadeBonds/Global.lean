/-
  Solana/Protocols/MarinadeBonds/Global.lean — Marinade Validator Bonds Formal Model & 3 Universal Laws
  Program ID: `vBoNdEvzMrSai7is21XgVYik65mqtaKXuSdMBJ1xkW4` (`lib.rs:38`), `overflow-checks = true` (`Cargo.toml:21`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
import Solana.Protocols.MarinadeBonds.Shared
namespace Solana.Protocols.MarinadeBonds
open Solana.Runtime Solana.Protocols.SplToken Solana.Ecosystem.FirstPrinciples
/-! ### 1. Verbatim Instruction Transitions (`instructions/{bond,withdraw,settlement}/*.rs`) -/
/-- `instructions/bond/fund_bond.rs:61-141`. -/
def stepFundBond (w : BondsWorld) (lamports : Nat) (locked active : Bool) : RuntimeResult BondsWorld :=
  if w.config.paused then .error (.ProgramError 6000)
  else if locked then .error (.ProgramError 6012)
  else if !active then .error (.ProgramError 6013)
  else .ok { w with bondStakeLamports := w.bondStakeLamports + lamports }
/-- `instructions/withdraw/init_withdraw_request.rs:66-100`. -/
def stepInitWithdrawRequest (w : BondsWorld) (signer : Pubkey) (amount : Nat) : RuntimeResult BondsWorld :=
  if w.config.paused then .error (.ProgramError 6000)
  else if !isBondAuthority w signer then .error (.ProgramError 6020)
  else match w.withdrawReq with
    | some _ => .error (.ProgramError 6021)
    | none   => .ok { w with withdrawReq := some {
        voteAccount := w.bond.voteAccount, bond := w.bond.config,
        epoch := w.epoch, requestedAmount := amount, withdrawnAmount := 0 } }
/-- `instructions/withdraw/claim_withdraw_request.rs:111-301`. -/
def stepClaimWithdrawRequest (w : BondsWorld) (signer withdrawer : Pubkey) (stakeLamports : Nat) :
    RuntimeResult BondsWorld :=
  if w.config.paused then .error (.ProgramError 6000)
  else if !isBondAuthority w signer then .error (.ProgramError 6020)
  else match w.withdrawReq with
    | none    => .error (.ProgramError 6022)
    | some wr =>
      if !(wr.epoch + w.config.withdrawLockupEpochs < w.epoch) then .error (.ProgramError 6023)
      else if stakeLamports > w.bondStakeLamports then .error (.ProgramError 6024)
      else
        let remaining := wr.requestedAmount - wr.withdrawnAmount
        if remaining == 0 then .error (.ProgramError 6025)
        else
          let minSize := minimalStakeSize w.stakeRentReserve w.config
          if stakeLamports > remaining then
            if stakeLamports - remaining < minSize then .error (.ProgramError 6026)
            else if remaining < minSize then .error (.ProgramError 6027)
            else .ok { w with
              bondStakeLamports := w.bondStakeLamports - remaining
              withdrawReq := some { wr with withdrawnAmount := wr.withdrawnAmount + remaining }
              userBalance := fun u => if u = withdrawer then w.userBalance u + remaining else w.userBalance u }
          else .ok { w with
            bondStakeLamports := w.bondStakeLamports - stakeLamports
            withdrawReq := some { wr with withdrawnAmount := wr.withdrawnAmount + stakeLamports }
            userBalance := fun u => if u = withdrawer then w.userBalance u + stakeLamports else w.userBalance u }
/-- `instructions/withdraw/cancel_withdraw_request.rs:57-77`. -/
def stepCancelWithdrawRequest (w : BondsWorld) (signer : Pubkey) : RuntimeResult BondsWorld :=
  if w.config.paused then .error (.ProgramError 6000)
  else if !isBondAuthority w signer then .error (.ProgramError 6020)
  else match w.withdrawReq with | none => .error (.ProgramError 6022) | some _ => .ok { w with withdrawReq := none }
/-- `instructions/settlement/fund_settlement.rs:135-464`. -/
def stepFundSettlement (w : BondsWorld) (operator : Pubkey)
    (stakeLamports splitRentExempt : Nat) (splitRentPayer : Pubkey) : RuntimeResult BondsWorld :=
  if w.config.paused then .error (.ProgramError 6000)
  else if operator != w.config.operatorAuthority then .error (.ProgramError 6030)
  else match w.settlement with
    | none    => .error (.ProgramError 6031)
    | some st =>
      if st.lamportsFunded >= st.maxTotalClaim then .ok w
      else if stakeLamports > w.bondStakeLamports then .error (.ProgramError 6032)
      else
        let minSize := minimalStakeSize w.stakeRentReserve w.config
        if !(stakeLamports > minSize) then .error (.ProgramError 6033)
        else
          let needed := (st.maxTotalClaim - st.lamportsFunded) + minSize
          if !(stakeLamports > needed && stakeLamports - needed >= minSize + splitRentExempt) then .ok { w with
            bondStakeLamports := w.bondStakeLamports - stakeLamports
            settlementStakeLamports := w.settlementStakeLamports + stakeLamports
            settlement := some { st with lamportsFunded := st.lamportsFunded + (stakeLamports - minSize) } }
          else if st.splitRentCollector.isSome then .error (.ProgramError 6034)
          else .ok { w with
            bondStakeLamports := w.bondStakeLamports - (needed + splitRentExempt)
            settlementStakeLamports := w.settlementStakeLamports + (needed + splitRentExempt)
            settlement := some { st with
              lamportsFunded := st.lamportsFunded + (st.maxTotalClaim - st.lamportsFunded)
              splitRentCollector := some splitRentPayer, splitRentAmount := splitRentExempt } }
/-- `instructions/settlement/claim_settlement.rs:124-304`. -/
def stepClaimSettlementV2 (w : BondsWorld) (beneficiary : Pubkey)
    (index claim : Nat) (stakeFromKey stakeToKey : Pubkey) : RuntimeResult BondsWorld :=
  if w.config.paused then .error (.ProgramError 6000)
  else if stakeFromKey == stakeToKey then .error (.ProgramError 6040)
  else match w.settlement, w.settlementClaims with
    | some st, some sc =>
      if !(st.epochCreatedFor + w.config.epochsToClaimSettlement >= w.epoch) then .error (.ProgramError 6041)
      else if !(st.slotCreatedAt + w.config.slotsToStartSettlementClaiming <= w.slot) then .error (.ProgramError 6042)
      else if sc.settlement != w.settlementPubkey then .error (.ProgramError 6043)
      else match bitmapTryToSet sc index with
        | .error e => .error e
        | .ok (fresh, sc') =>
          if !fresh then .error (.ProgramError 6044)
          else if st.lamportsClaimed + claim > st.maxTotalClaim then .error (.ProgramError 6045)
          else if st.merkleNodesClaimed + 1 > st.maxMerkleNodes then .error (.ProgramError 6046)
          else if w.settlementStakeLamports < claim + minimalStakeSize w.stakeRentReserve w.config &&
                  w.settlementStakeLamports != claim then .error (.ProgramError 6047)
          else match w.merkleLeaf index with
            | some (b, c) =>
              if b == beneficiary && c == claim then .ok { w with
                settlementStakeLamports := w.settlementStakeLamports - claim
                settlementClaims := some sc'
                settlement := some { st with lamportsClaimed := st.lamportsClaimed + claim,
                                             merkleNodesClaimed := st.merkleNodesClaimed + 1 }
                userBalance := fun u => if u = beneficiary then w.userBalance u + claim else w.userBalance u }
              else .error (.ProgramError 6048)
            | none => .error (.ProgramError 6048)
    | _, _ => .error (.ProgramError 6031)
/-- `instructions/settlement/close_settlement.rs:97-137`. -/
def stepCloseSettlementV2 (w : BondsWorld) : RuntimeResult BondsWorld :=
  if w.config.paused then .error (.ProgramError 6000)
  else match w.settlement, w.settlementClaims with
    | some st, some _ =>
      if !(st.epochCreatedFor + w.config.epochsToClaimSettlement < w.epoch) then .error (.ProgramError 6050)
      else if st.splitRentCollector.isSome && w.settlementStakeLamports < st.splitRentAmount then .error (.ProgramError 6051)
      else .ok { w with
        settlementStakeLamports := w.settlementStakeLamports - (if st.splitRentCollector.isSome then st.splitRentAmount else 0)
        settlement := none, settlementClaims := none }
    | _, _ => .error (.ProgramError 6031)
/-! ### 2. Transition System & Global Inductive Invariant -/
inductive BondsAction where
  | fundBond (lamports : Nat) (locked active : Bool)
  | initWithdraw (signer : Pubkey) (amount : Nat)
  | claimWithdraw (signer withdrawer : Pubkey) (stakeLamports : Nat)
  | cancelWithdraw (signer : Pubkey)
  | fundSettlement (operator : Pubkey) (stakeLamports splitRentExempt : Nat) (splitRentPayer : Pubkey)
  | claimSettlement (beneficiary : Pubkey) (index claim : Nat) (stakeFromKey stakeToKey : Pubkey)
  | closeSettlement
def bondsStep (w : BondsWorld) : BondsAction → RuntimeResult BondsWorld
  | .fundBond lam locked active            => stepFundBond w lam locked active
  | .initWithdraw signer amt               => stepInitWithdrawRequest w signer amt
  | .claimWithdraw signer wd lam           => stepClaimWithdrawRequest w signer wd lam
  | .cancelWithdraw signer                 => stepCancelWithdrawRequest w signer
  | .fundSettlement op lam rent payer      => stepFundSettlement w op lam rent payer
  | .claimSettlement ben idx clm kFrom kTo => stepClaimSettlementV2 w ben idx clm kFrom kTo
  | .closeSettlement                       => stepCloseSettlementV2 w
def isPermissionlessAction : BondsAction → Prop
  | .fundBond _ _ _ | .claimSettlement _ _ _ _ _ | .closeSettlement => True
  | _ => False
def GlobalInv (attacker : Pubkey) (w : BondsWorld) : Prop :=
  w.bondMintInfo.programKind = .splToken ∧ w.bondMintInfo.freezeAuthority = none ∧
  (∀ wr, w.withdrawReq = some wr → wr.withdrawnAmount ≤ wr.requestedAmount) ∧
  (w.settlement.isSome ↔ w.settlementClaims.isSome) ∧
  (∀ st sc, w.settlement = some st → w.settlementClaims = some sc →
    sc.settlement = w.settlementPubkey ∧ sc.maxRecords = st.maxMerkleNodes ∧
    st.lamportsClaimed ≤ st.maxTotalClaim ∧ st.merkleNodesClaimed ≤ st.maxMerkleNodes ∧
    (st.lamportsFunded > st.lamportsClaimed →
      w.settlementStakeLamports ≥ (st.lamportsFunded - st.lamportsClaimed) +
        minimalStakeSize w.stakeRentReserve w.config + st.splitRentAmount) ∧
    (st.splitRentCollector.isNone → st.splitRentAmount = 0) ∧
    (st.lamportsFunded < st.maxTotalClaim → st.splitRentAmount = 0) ∧
    sumRange st.maxMerkleNodes (unclaimedClaimAt w sc) ≤ st.maxTotalClaim - st.lamportsClaimed ∧
    sumRange st.maxMerkleNodes (unclaimedNodeAt w sc) ≤ st.maxMerkleNodes - st.merkleNodesClaimed ∧
    (∀ i b c, w.merkleLeaf i = some (b, c) → b ≠ attacker))
/-! ### 3. Unpacking Lemma, Bitmap Non-Replay & Invariant Preservation -/
theorem stepClaimSettlementV2_ok {w w' : BondsWorld} {ben kf kt : Pubkey} {idx clm : Nat}
    (hOk : stepClaimSettlementV2 w ben idx clm kf kt = .ok w') :
    ∃ st sc, w.settlement = some st ∧ w.settlementClaims = some sc ∧
      idx < sc.maxRecords ∧ sc.bitmap idx = false ∧
      st.lamportsClaimed + clm ≤ st.maxTotalClaim ∧ st.merkleNodesClaimed + 1 ≤ st.maxMerkleNodes ∧
      w.merkleLeaf idx = some (ben, clm) ∧
      w' = { w with
        settlementStakeLamports := w.settlementStakeLamports - clm
        settlementClaims := some { sc with bitmap := fun i => if i = idx then true else sc.bitmap i }
        settlement := some { st with lamportsClaimed := st.lamportsClaimed + clm, merkleNodesClaimed := st.merkleNodesClaimed + 1 }
        userBalance := fun u => if u = ben then w.userBalance u + clm else w.userBalance u } := by
  unfold stepClaimSettlementV2 at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases hSt : w.settlement with
  | none => rw [hSt] at hOk; cases hOk
  | some st =>
    cases hSc : w.settlementClaims with
    | none => rw [hSt, hSc] at hOk; cases hOk
    | some sc =>
      rw [hSt, hSc] at hOk; dsimp only at hOk
      obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
      cases hBit : bitmapTryToSet sc idx with
      | error _ => rw [hBit] at hOk; cases hOk
      | ok res =>
        rcases res with ⟨fresh, sc'⟩; rw [hBit] at hOk; dsimp only at hOk
        obtain ⟨hFr, hOk⟩ := ite_err_ok hOk; obtain ⟨hC1, hOk⟩ := dite_err_ok hOk
        obtain ⟨hC2, hOk⟩ := dite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
        cases hLeaf : w.merkleLeaf idx with
        | none => rw [hLeaf] at hOk; cases hOk
        | some bc =>
          rcases bc with ⟨b, c⟩; rw [hLeaf] at hOk; dsimp only at hOk
          split at hOk
          · rename_i hM
            have hB : b = ben := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hM).1
            have hC : c = clm := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hM).2
            subst hB; subst hC; injection hOk with hw'; unfold bitmapTryToSet at hBit
            split at hBit
            · rename_i hLt
              split at hBit
              · injection hBit with hP; cases hP; simp at hFr
              · rename_i hBmF; injection hBit with hP; cases hP
                exact ⟨st, sc, rfl, rfl, hLt, Bool.eq_false_iff.mpr hBmF, by omega, by omega, rfl, hw'.symm⟩
            · cases hBit
          · cases hOk
/-- **Bitmap Non-Replay (`claim_settlement.rs:137-141`, `utils/bitmap.rs:36-44`)**. -/
theorem claimSettlementV2_no_replay {w w' : BondsWorld} {ben ben2 : Pubkey}
    {idx clm clm2 : Nat} {kf kt kf2 kt2 : Pubkey}
    (h1 : stepClaimSettlementV2 w ben idx clm kf kt = .ok w') :
    ∃ e, stepClaimSettlementV2 w' ben2 idx clm2 kf2 kt2 = .error e := by
  obtain ⟨st, sc, _, _, hLt, _, _, _, _, rfl⟩ := stepClaimSettlementV2_ok h1
  unfold stepClaimSettlementV2; dsimp only
  cases w.config.paused
  · cases (kf2 == kt2)
    · cases (!decide (st.epochCreatedFor + w.config.epochsToClaimSettlement ≥ w.epoch))
      · cases (!decide (st.slotCreatedAt + w.config.slotsToStartSettlementClaiming ≤ w.slot))
        · cases (sc.settlement != w.settlementPubkey)
          · exact ⟨.ProgramError 6044, by simp [bitmapTryToSet, hLt]⟩
          · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem stepFundBond_preserves_inv {attacker : Pubkey} {w w' : BondsWorld} {lam : Nat} {l a : Bool}
    (hInv : GlobalInv attacker w) (hOk : stepFundBond w lam l a = .ok w') : GlobalInv attacker w' := by
  unfold stepFundBond at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_ok hOk; injection hOk with hw'; subst hw'; exact hInv
theorem stepInitWithdrawRequest_preserves_inv {attacker : Pubkey} {w w' : BondsWorld}
    {s : Pubkey} {amt : Nat} (hInv : GlobalInv attacker w)
    (hOk : stepInitWithdrawRequest w s amt = .ok w') : GlobalInv attacker w' := by
  unfold stepInitWithdrawRequest at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases hWr : w.withdrawReq with
  | some _ => rw [hWr] at hOk; cases hOk
  | none =>
    rw [hWr] at hOk; injection hOk with hw'; subst hw'; rcases hInv with ⟨h1, h2, _, h4, h5⟩
    exact ⟨h1, h2, (fun wr h => by injection h with h; subst h; exact Nat.zero_le _), h4, h5⟩
theorem stepClaimWithdrawRequest_preserves_inv {attacker : Pubkey} {w w' : BondsWorld}
    {s wd : Pubkey} {lam : Nat} (hInv : GlobalInv attacker w)
    (hOk : stepClaimWithdrawRequest w s wd lam = .ok w') : GlobalInv attacker w' := by
  unfold stepClaimWithdrawRequest at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases hWr : w.withdrawReq with
  | none => rw [hWr] at hOk; cases hOk
  | some wr =>
    rw [hWr] at hOk; dsimp only at hOk
    obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := dite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
    rcases hInv with ⟨h1, h2, h3, h4, h5⟩; have hLe := h3 wr hWr
    split at hOk
    · obtain ⟨_, hOk⟩ := dite_err_ok hOk; obtain ⟨_, hOk⟩ := dite_err_ok hOk; injection hOk with hw'; subst hw'
      exact ⟨h1, h2, (fun wr' h => by injection h with h; subst h; dsimp only; omega), h4, h5⟩
    · injection hOk with hw'; subst hw'
      exact ⟨h1, h2, (fun wr' h => by injection h with h; subst h; dsimp only; omega), h4, h5⟩
theorem stepCancelWithdrawRequest_preserves_inv {attacker : Pubkey} {w w' : BondsWorld} {s : Pubkey}
    (hInv : GlobalInv attacker w) (hOk : stepCancelWithdrawRequest w s = .ok w') : GlobalInv attacker w' := by
  unfold stepCancelWithdrawRequest at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases hWr : w.withdrawReq with
  | none => rw [hWr] at hOk; cases hOk
  | some _ => rw [hWr] at hOk; injection hOk with hw'; subst hw'; rcases hInv with ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, (fun _ h => nomatch h), h4, h5⟩
theorem stepFundSettlement_preserves_inv {attacker : Pubkey} {w w' : BondsWorld}
    {op payer : Pubkey} {lam rent : Nat} (hInv : GlobalInv attacker w)
    (hOk : stepFundSettlement w op lam rent payer = .ok w') : GlobalInv attacker w' := by
  unfold stepFundSettlement at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases hSt : w.settlement with
  | none => rw [hSt] at hOk; cases hOk
  | some st =>
    rw [hSt] at hOk; dsimp only at hOk
    split at hOk
    · injection hOk with hw'; subst hw'; exact hInv
    · obtain ⟨_, hOk⟩ := dite_err_ok hOk; obtain ⟨hGtMin, hOk⟩ := ite_err_ok hOk
      have hLamGt : lam > minimalStakeSize w.stakeRentReserve w.config := by simpa using hGtMin
      rcases hInv with ⟨h1, h2, h3, h4, h5⟩
      split at hOk
      · injection hOk with hw'; subst hw'
        refine ⟨h1, h2, h3, by simpa [hSt] using h4, fun st' sc hSt' hSc => ?_⟩
        injection hSt' with hSt'; subst hSt'; obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs6b, hs7, hs8, hs9⟩ := h5 st sc hSt hSc
        have hR0 : st.splitRentAmount = 0 := hs6b (by omega)
        refine ⟨hs1, hs2, hs3, hs4, ?_, hs6, (fun _ => hR0), hs7, hs8, hs9⟩
        intro _; dsimp only at *
        by_cases hf : st.lamportsFunded > st.lamportsClaimed
        · have := hs5 hf; omega
        · omega
      · obtain ⟨hNoCol, hOk⟩ := ite_err_ok hOk; injection hOk with hw'; subst hw'
        refine ⟨h1, h2, h3, by simpa [hSt] using h4, fun st' sc hSt' hSc => ?_⟩
        injection hSt' with hSt'; subst hSt'; obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, _, hs7, hs8, hs9⟩ := h5 st sc hSt hSc
        have hR0 : st.splitRentAmount = 0 := hs6 (by cases hC : st.splitRentCollector <;> simp_all)
        refine ⟨hs1, hs2, hs3, hs4, ?_, (fun h => by simp at h), (fun hlt => by dsimp only at hlt; omega), hs7, hs8, hs9⟩
        intro _; dsimp only at *
        by_cases hf : st.lamportsFunded > st.lamportsClaimed
        · have := hs5 hf; omega
        · omega
theorem stepClaimSettlementV2_preserves_inv {attacker : Pubkey} {w w' : BondsWorld}
    {ben kf kt : Pubkey} {idx clm : Nat} (hInv : GlobalInv attacker w)
    (hOk : stepClaimSettlementV2 w ben idx clm kf kt = .ok w') : GlobalInv attacker w' := by
  obtain ⟨st, sc, hSt, hSc, hLt, hBmF, hC1, hC2, hLeaf, rfl⟩ := stepClaimSettlementV2_ok hOk
  rcases hInv with ⟨h1, h2, h3, _, h5⟩; obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs6b, hs7, hs8, hs9⟩ := h5 st sc hSt hSc
  have hLtMax : idx < st.maxMerkleNodes := by omega
  refine ⟨h1, h2, h3, by simp, fun st' sc'' hSt' hSc'' => ?_⟩
  injection hSt' with hSt'; subst hSt'; injection hSc'' with hSc''; subst hSc''
  let sc' : SettlementClaims := { sc with bitmap := fun i => if i = idx then true else sc.bitmap i }
  let w' : BondsWorld := { w with
    settlementStakeLamports := w.settlementStakeLamports - clm, settlementClaims := some sc'
    settlement := some { st with lamportsClaimed := st.lamportsClaimed + clm, merkleNodesClaimed := st.merkleNodesClaimed + 1 }
    userBalance := fun u => if u = ben then w.userBalance u + clm else w.userBalance u }
  refine ⟨hs1, hs2, hC1, hC2, (fun hGt => by dsimp only at hGt ⊢; have := hs5 (by omega); omega), hs6, hs6b, ?_, ?_, hs9⟩
  · have hClr := sumRange_clear_index (n := st.maxMerkleNodes) (idx := idx) (f := unclaimedClaimAt w sc) hLtMax
    have hAt : unclaimedClaimAt w sc idx = clm := by simp [unclaimedClaimAt, hBmF, hLeaf]
    have hEqF : unclaimedClaimAt w' sc' = (fun i => if i = idx then 0 else unclaimedClaimAt w sc i) := by
      funext i; by_cases hi : i = idx <;> simp [w', sc', unclaimedClaimAt, hi]
    change sumRange st.maxMerkleNodes (unclaimedClaimAt w' sc') ≤ st.maxTotalClaim - (st.lamportsClaimed + clm); rw [hEqF]; omega
  · have hClr := sumRange_clear_index (n := st.maxMerkleNodes) (idx := idx) (f := unclaimedNodeAt w sc) hLtMax
    have hAt : unclaimedNodeAt w sc idx = 1 := by simp [unclaimedNodeAt, hBmF, hLeaf]
    have hEqF : unclaimedNodeAt w' sc' = (fun i => if i = idx then 0 else unclaimedNodeAt w sc i) := by
      funext i; by_cases hi : i = idx <;> simp [w', sc', unclaimedNodeAt, hi]
    change sumRange st.maxMerkleNodes (unclaimedNodeAt w' sc') ≤ st.maxMerkleNodes - (st.merkleNodesClaimed + 1); rw [hEqF]; omega
theorem stepCloseSettlementV2_preserves_inv {attacker : Pubkey} {w w' : BondsWorld}
    (hInv : GlobalInv attacker w) (hOk : stepCloseSettlementV2 w = .ok w') : GlobalInv attacker w' := by
  unfold stepCloseSettlementV2 at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
  cases hSt : w.settlement with
  | none => rw [hSt] at hOk; cases hOk
  | some st =>
    cases hSc : w.settlementClaims with
    | none => rw [hSt, hSc] at hOk; cases hOk
    | some sc =>
      rw [hSt, hSc] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk; obtain ⟨_, hOk⟩ := ite_err_ok hOk
      injection hOk with hw'; subst hw'; rcases hInv with ⟨h1, h2, h3, _, _⟩; exact ⟨h1, h2, h3, by simp, (fun _ _ h => nomatch h)⟩
theorem bondsStep_preserves_inv {attacker : Pubkey} {w w' : BondsWorld} {a : BondsAction}
    (hInv : GlobalInv attacker w) (hOk : bondsStep w a = .ok w') : GlobalInv attacker w' := by
  cases a with
  | fundBond _ _ _ => exact stepFundBond_preserves_inv hInv hOk
  | initWithdraw _ _ => exact stepInitWithdrawRequest_preserves_inv hInv hOk
  | claimWithdraw _ _ _ => exact stepClaimWithdrawRequest_preserves_inv hInv hOk
  | cancelWithdraw _ => exact stepCancelWithdrawRequest_preserves_inv hInv hOk
  | fundSettlement _ _ _ _ => exact stepFundSettlement_preserves_inv hInv hOk
  | claimSettlement _ _ _ _ _ => exact stepClaimSettlementV2_preserves_inv hInv hOk
  | closeSettlement => exact stepCloseSettlementV2_preserves_inv hInv hOk
/-! ### 4. First-Principles Ecosystem Instantiation & The 3 Universal Laws -/
def maturedSettlementClaim (u : Pubkey) (w : BondsWorld) : Nat :=
  match w.settlement, w.settlementClaims with
  | some st, some sc =>
    if st.lamportsFunded >= st.maxTotalClaim && st.epochCreatedFor + w.config.epochsToClaimSettlement >= w.epoch &&
       st.slotCreatedAt + w.config.slotsToStartSettlementClaiming <= w.slot then
      if 0 < st.maxMerkleNodes && sc.bitmap 0 == false then
        match w.merkleLeaf 0 with | some (b, c) => if b == u then c else 0 | none => 0
      else 0
    else 0
  | _, _ => 0
def bondsEco (init : BondsWorld → Prop) : DeFiEcosystem BondsWorld BondsAction where
  sys := { init := init, step := bondsStep }; isPermissionless := isPermissionlessAction
  netValue := fun u w => w.userBalance u; vaultBal := fun w _ => w.settlementStakeLamports
  vaultLiabilities := fun w _ => match w.settlement with | some st => st.lamportsFunded - st.lamportsClaimed | none => 0
  maturedClaim := fun u _ w => maturedSettlementClaim u w; receivedValue := fun u w w' => w'.userBalance u - w.userBalance u
/-- **Law I (`NoRiskFreeExtraction`)**: No permissionless sequence can increase attacker balance. -/
theorem marinadeBonds_law1_noRiskFreeExtraction (attacker : Pubkey) (init : BondsWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv attacker w) : NoRiskFreeExtraction (bondsEco init) attacker := by
  have hReach := inductive_invariant (bondsEco init).sys (GlobalInv attacker) hInit (fun _ _ _ => bondsStep_preserves_inv)
  apply noRiskFreeExtraction_of_step _ (GlobalInv attacker) attacker hReach (fun _ _ _ => bondsStep_preserves_inv)
  intro w a w' hInv hPerm hStep; dsimp [bondsEco] at hStep ⊢
  cases a with
  | fundBond _ _ _ =>
    unfold bondsStep stepFundBond at hStep; obtain ⟨_, hStep⟩ := ite_err_ok hStep
    obtain ⟨_, hStep⟩ := ite_err_ok hStep; obtain ⟨_, hStep⟩ := ite_err_ok hStep
    injection hStep with hw'; subst hw'; exact Nat.le_refl _
  | closeSettlement =>
    unfold bondsStep stepCloseSettlementV2 at hStep; obtain ⟨_, hStep⟩ := ite_err_ok hStep
    cases hSt : w.settlement with
    | none => rw [hSt] at hStep; cases hStep
    | some st =>
      cases hSc : w.settlementClaims with
      | none => rw [hSt, hSc] at hStep; cases hStep
      | some sc =>
        rw [hSt, hSc] at hStep; dsimp only at hStep; obtain ⟨_, hStep⟩ := ite_err_ok hStep
        obtain ⟨_, hStep⟩ := ite_err_ok hStep; injection hStep with hw'; subst hw'; exact Nat.le_refl _
  | claimSettlement ben idx clm kf kt =>
    obtain ⟨st, sc, hSt, hSc, _, _, _, _, hLeaf, rfl⟩ := stepClaimSettlementV2_ok hStep
    have hNeAtt : ben ≠ attacker := (hInv.2.2.2.2 st sc hSt hSc).2.2.2.2.2.2.2.2.2 idx ben clm hLeaf
    simp [Ne.symm hNeAtt]
  | initWithdraw _ _ | claimWithdraw _ _ _ | cancelWithdraw _ | fundSettlement _ _ _ _ => cases hPerm
/-- **Law II (`GlobalVaultSolvency`)**: `settlementStakeLamports ≥ lamportsFunded - lamportsClaimed`. -/
theorem marinadeBonds_law2_globalVaultSolvency (attacker : Pubkey) (init : BondsWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv attacker w) : GlobalVaultSolvency (bondsEco init) := by
  apply globalVaultSolvency_of_inv _ (GlobalInv attacker) hInit (fun _ _ _ => bondsStep_preserves_inv)
  intro w _ hInv; dsimp [bondsEco]
  cases hSt : w.settlement with
  | none => exact Nat.zero_le _
  | some st =>
    have hScSome := hInv.2.2.2.1.mp (by simp [hSt])
    cases hSc : w.settlementClaims with
    | none => simp [hSc] at hScSome
    | some sc =>
      have hSolv := (hInv.2.2.2.2 st sc hSt hSc).2.2.2.2.1; dsimp only
      by_cases hf : st.lamportsFunded > st.lamportsClaimed
      · have := hSolv hf; omega
      · omega
/-- **Law III (`VaultLiveness`)**: Unpaused staker with positive matured claim can permissionlessly claim. -/
theorem marinadeBonds_law3_vaultLiveness (attacker : Pubkey) (init : BondsWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv attacker w) :
    VaultLiveness (bondsEco init) (fun w => !w.config.paused) := by
  apply vaultLiveness_of_inv _ (GlobalInv attacker) (fun w => !w.config.paused) hInit (fun _ _ _ => bondsStep_preserves_inv)
  intro w u _ hInv hUnp hPos; dsimp [bondsEco, maturedSettlementClaim] at hPos
  cases hSt : w.settlement with
  | none => rw [hSt] at hPos; cases hPos
  | some st =>
    cases hSc : w.settlementClaims with
    | none => rw [hSt, hSc] at hPos; cases hPos
    | some sc =>
      rw [hSt, hSc] at hPos; dsimp only at hPos
      split at hPos
      · rename_i hReady; split at hPos
        · rename_i hLeaf0
          cases hM : w.merkleLeaf 0 with
          | none => rw [hM] at hPos; cases hPos
          | some bc =>
            rcases bc with ⟨b, c⟩; rw [hM] at hPos; dsimp only at hPos
            split at hPos
            · rename_i hBu
              have hBuEq : b = u := beq_iff_eq.mp hBu
              have hReady' := (Bool.and_eq_true _ _).mp hReady; have hReady'' := (Bool.and_eq_true _ _).mp hReady'.1
              have hFunded : st.lamportsFunded ≥ st.maxTotalClaim := decide_eq_true_eq.mp hReady''.1
              have hUnexp : st.epochCreatedFor + w.config.epochsToClaimSettlement ≥ w.epoch := decide_eq_true_eq.mp hReady''.2
              have hSlot : st.slotCreatedAt + w.config.slotsToStartSettlementClaiming ≤ w.slot := decide_eq_true_eq.mp hReady'.2
              have hL0 := (Bool.and_eq_true _ _).mp hLeaf0
              have hMaxPos : 0 < st.maxMerkleNodes := decide_eq_true_eq.mp hL0.1
              have hBmF : sc.bitmap 0 = false := beq_iff_eq.mp hL0.2
              obtain ⟨hs1, hs2, hs3, hs4, hs5, _, _, hs7, hs8, _⟩ := hInv.2.2.2.2 st sc hSt hSc
              have hClmLe : c ≤ st.maxTotalClaim - st.lamportsClaimed := by
                have := le_sumRange (n := st.maxMerkleNodes) (i := 0) (f := unclaimedClaimAt w sc) hMaxPos
                simp [unclaimedClaimAt, hBmF, hM] at this; omega
              have hNodeLe : 1 ≤ st.maxMerkleNodes - st.merkleNodesClaimed := by
                have := le_sumRange (n := st.maxMerkleNodes) (i := 0) (f := unclaimedNodeAt w sc) hMaxPos
                simp [unclaimedNodeAt, hBmF, hM] at this; omega
              have hPausedF : w.config.paused = false := Bool.eq_false_iff.mpr (by simpa using hUnp)
              have hBalGe : w.settlementStakeLamports ≥ c + minimalStakeSize w.stakeRentReserve w.config := by
                have := hs5 (by omega); omega
              let sc' : SettlementClaims := { sc with bitmap := fun i => if i = 0 then true else sc.bitmap i }
              let w' : BondsWorld := { w with
                settlementStakeLamports := w.settlementStakeLamports - c, settlementClaims := some sc'
                settlement := some { st with lamportsClaimed := st.lamportsClaimed + c, merkleNodesClaimed := st.merkleNodesClaimed + 1 }
                userBalance := fun x => if x = u then w.userBalance x + c else w.userBalance x }
              refine ⟨.claimSettlement u 0 c 0 1, w', trivial, ?_, ?_⟩
              · dsimp [bondsEco, bondsStep, stepClaimSettlementV2]
                have hNotCap1 : ¬(st.lamportsClaimed + c > st.maxTotalClaim) := by omega
                have hNotCap2 : ¬(st.merkleNodesClaimed + 1 > st.maxMerkleNodes) := by omega
                have hNotInsuff : ¬(w.settlementStakeLamports < c + minimalStakeSize w.stakeRentReserve w.config) := by omega
                have hLtSc : 0 < sc.maxRecords := by omega
                simp [w', sc', hPausedF, hSt, hSc, hUnexp, hSlot, hs1, bitmapTryToSet, hLtSc, hBmF, hNotCap1, hNotCap2, hNotInsuff, hM, hBuEq]
              · dsimp [bondsEco, w', maturedSettlementClaim]; simp [hSt, hSc, hReady, hM, hBu, hMaxPos, hBmF]
            · omega
        · omega
      · omega
end Solana.Protocols.MarinadeBonds
