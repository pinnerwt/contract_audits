/-
  Solana/Protocols/GmxSolana/PerpsCpiSpec.lean — Caller-Facing CPI Hoare Specifications
  for GMX Solana (`GMTrade` — `programs/store/src/`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.GmxSolana.PerpsGlobal

namespace Solana.Protocols.GmxSolana.PerpsCpiSpec
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Protocols.GmxSolana.Perps

/-- Pinned target `FeatureSet` for GMX Solana (Agave / SBPFv2). -/
def GMX_SOLANA_FEATURES : FeatureSet := FeatureSet.v2

/-- **CPI Spec 1 (`create_order_v2`)**: preserves `GlobalInv s'` and frame on all
    markets, positions, other orders, and token accounts outside `{srcPk, escrowPk}`. -/
theorem cpi_create_order_spec
    {s s' : PerpsState} {mktIdx ordIdx : Nat}
    {ownerPk srcPk escrowPk : Pubkey} {collDelta sizeDelta : Nat}
    (hInv : GlobalInv s)
    (hDisjSrc : DisjointAccounts s none (some ordIdx) srcPk)
    (hDisjEsc : DisjointAccounts s none (some ordIdx) escrowPk)
    (hOk : stepCreateOrder s mktIdx ordIdx ownerPk srcPk escrowPk collDelta sizeDelta = .ok s') :
    GlobalInv s' ∧ s'.markets = s.markets ∧ s'.positions = s.positions ∧
    (∀ j, j ≠ ordIdx → s'.orders j = s.orders j) ∧
    (∀ pk, pk ≠ srcPk → pk ≠ escrowPk → s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv := stepCreateOrder_preserves_inv hInv hDisjSrc hDisjEsc hOk
  unfold stepCreateOrder at hOk
  cases hm : s.markets mktIdx with | none => rw [hm] at hOk; cases hOk | some m =>
  rw [hm] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk
  cases hmint : s.tokens.mints m.collateralMint with | none => rw [hmint] at hOk; cases hOk | some mint =>
  rw [hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken srcPk m.collateralMint escrowPk ownerPk true collDelta mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk
  | ok out =>
    rw [ht] at hOk; dsimp only at hOk; cases hOk
    obtain ⟨_, hFrame, _, _⟩ := transferChecked_props hNe ht
    exact ⟨hGInv, rfl, rfl, fun j hj => by simp [PerpsState.setOrder, hj], hFrame⟩

/-- **CPI Spec 2 (`execute_increase_or_swap_order_v2`)**: preserves `GlobalInv s'` and frame. -/
theorem cpi_increase_position_spec
    {s s' : PerpsState} {ordIdx posIdx : Nat}
    {caller : Pubkey} {indexPrice : Price} {feePool feeRecv : Nat}
    (hInv : GlobalInv s)
    (hDisj : ∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
      DisjointAccounts s (some o.marketIdx) (some ordIdx) o.escrow ∧
      DisjointAccounts s (some o.marketIdx) (some ordIdx) m.vault)
    (hOk : stepIncreasePosition s ordIdx posIdx caller indexPrice feePool feeRecv = .ok s') :
    GlobalInv s' ∧
    (∀ j, j ≠ ordIdx → s'.orders j = s.orders j) ∧
    (∀ j, j ≠ posIdx → s'.positions j = s.positions j) ∧
    (∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
      (∀ j, j ≠ o.marketIdx → s'.markets j = s.markets j) ∧
      (∀ pk, pk ≠ o.escrow → pk ≠ m.vault → s'.tokens.accounts pk = s.tokens.accounts pk)) := by
  have hGInv := stepIncreasePosition_preserves_inv hInv hDisj hOk
  unfold stepIncreasePosition at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ho : s.orders ordIdx with | none => rw [ho] at hOk; cases hOk | some o =>
  cases hp : s.positions posIdx with | none => rw [ho, hp] at hOk; cases hOk | some p =>
  rw [ho, hp] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hm : s.markets o.marketIdx with | none => rw [hm] at hOk; cases hOk | some m =>
  rw [hm] at hOk; dsimp only at hOk; obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk
  cases hmint : s.tokens.mints m.collateralMint with | none => rw [hmint] at hOk; cases hOk | some mint =>
  rw [hmint] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken o.escrow m.collateralMint m.vault o.escrow true o.collateralDelta mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk
  | ok out =>
    rw [ht] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases he' : out.newState.accounts o.escrow with | none => rw [he'] at hOk; cases hOk | some e' =>
    rw [he'] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    obtain ⟨_, hFrame, _, _⟩ := transferChecked_props hNe ht
    refine ⟨hGInv, fun j hj => by simp [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hj],
            fun j hj => by simp [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hj], ?_⟩
    intro o0 m0 ho0 hm0; cases ho0; rw [hm] at hm0; cases hm0
    exact ⟨fun j hj => by simp [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hj], hFrame⟩

/-- **CPI Spec 3 (`execute_decrease_order_v2`)**: preserves `GlobalInv s'` and frame. -/
theorem cpi_decrease_position_spec
    {s s' : PerpsState} {ordIdx posIdx : Nat}
    {caller : Pubkey} {feePool feeRecv payoutToEscrow : Nat}
    (hInv : GlobalInv s)
    (hDisj : ∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
      DisjointAccounts s (some o.marketIdx) (some ordIdx) o.escrow ∧
      DisjointAccounts s (some o.marketIdx) (some ordIdx) m.vault)
    (hOk : stepDecreasePosition s ordIdx posIdx caller feePool feeRecv payoutToEscrow = .ok s') :
    GlobalInv s' ∧
    (∀ j, j ≠ ordIdx → s'.orders j = s.orders j) ∧
    (∀ j, j ≠ posIdx → s'.positions j = s.positions j) ∧
    (∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
      (∀ j, j ≠ o.marketIdx → s'.markets j = s.markets j) ∧
      (∀ pk, pk ≠ m.vault → pk ≠ o.escrow → s'.tokens.accounts pk = s.tokens.accounts pk)) := by
  have hGInv := stepDecreasePosition_preserves_inv hInv hDisj hOk
  unfold stepDecreasePosition at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ho : s.orders ordIdx with | none => rw [ho] at hOk; cases hOk | some o =>
  cases hp : s.positions posIdx with | none => rw [ho, hp] at hOk; cases hOk | some p =>
  rw [ho, hp] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hm : s.markets o.marketIdx with | none => rw [hm] at hOk; cases hOk | some m =>
  rw [hm] at hOk; dsimp only at hOk
  obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hmint : s.tokens.mints m.collateralMint with | none => rw [hmint] at hOk; cases hOk | some mint =>
  rw [hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken m.vault m.collateralMint o.escrow s.storeAuth true payoutToEscrow mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk
  | ok out =>
    rw [ht] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
    cases hv' : out.newState.accounts m.vault with | none => rw [hv'] at hOk; cases hOk | some v' =>
    rw [hv'] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; cases hOk
    obtain ⟨_, hFrame, _, _⟩ := transferChecked_props hNe ht
    refine ⟨hGInv, fun j hj => by simp [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hj],
            fun j hj => by simp [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hj], ?_⟩
    intro o0 m0 ho0 hm0; cases ho0; rw [hm] at hm0; cases hm0
    exact ⟨fun j hj => by simp [PerpsState.setOrder, PerpsState.setPosition, PerpsState.setMarket, hj], hFrame⟩

/-- **CPI Spec 4 (`close_order_v2`)**: preserves `GlobalInv s'` and frame. -/
theorem cpi_close_order_spec
    {s s' : PerpsState} {ordIdx : Nat} {caller dstPk mintPk : Pubkey}
    (hInv : GlobalInv s)
    (hDisj : ∀ o, s.orders ordIdx = some o →
      DisjointAccounts s none (some ordIdx) o.escrow ∧ DisjointAccounts s none (some ordIdx) dstPk)
    (hOk : stepCloseOrder s ordIdx caller dstPk mintPk = .ok s') :
    GlobalInv s' ∧ s'.markets = s.markets ∧ s'.positions = s.positions ∧
    (∀ j, j ≠ ordIdx → s'.orders j = s.orders j) ∧
    (∀ o, s.orders ordIdx = some o →
      ∀ pk, pk ≠ o.escrow → pk ≠ dstPk → s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv := stepCloseOrder_preserves_inv hInv hDisj hOk
  unfold stepCloseOrder at hOk
  cases ho : s.orders ordIdx with | none => rw [ho] at hOk; cases hOk | some o =>
  rw [ho] at hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hNe, hOk⟩ := ite_err_eq_ok hOk
  cases he : s.tokens.accounts o.escrow with | none => rw [he] at hOk; cases hOk | some e =>
  cases hmint : s.tokens.mints mintPk with | none => rw [he, hmint] at hOk; cases hOk | some mint =>
  rw [he, hmint] at hOk; dsimp only at hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases ht : transferChecked s.tokens .splToken o.escrow mintPk dstPk o.escrow true e.amount mint.decimals with
  | error _ => rw [ht] at hOk; cases hOk
  | ok out =>
    rw [ht] at hOk; dsimp only at hOk; cases hOk
    obtain ⟨_, hFrame, _, _⟩ := transferChecked_props hNe ht
    refine ⟨hGInv, rfl, rfl, fun j hj => by simp [hj], ?_⟩
    intro o0 ho0; cases ho0; exact hFrame

/-- Classic SPL Token restriction implies `isSafeMint` (Token-2022 transfer fees/hooks excluded). -/
theorem gmx_classic_spl_token_safe (m : Mint) (hSpl : m.programKind = .splToken) :
    isSafeMint m := Or.inl hSpl

/-- 4-way Assume-Guarantee Global Composition across `{createOrder, increase, decrease, closeOrder}`. -/
theorem gmx_perps_global_composition :
    ∀ {s s' : PerpsState}, GlobalInv s →
      ((∃ mktIdx ordIdx ownerPk srcPk escrowPk collDelta sizeDelta,
          DisjointAccounts s none (some ordIdx) srcPk ∧ DisjointAccounts s none (some ordIdx) escrowPk ∧
          stepCreateOrder s mktIdx ordIdx ownerPk srcPk escrowPk collDelta sizeDelta = .ok s') ∨
       (∃ ordIdx posIdx caller indexPrice feePool feeRecv,
          (∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
            DisjointAccounts s (some o.marketIdx) (some ordIdx) o.escrow ∧
            DisjointAccounts s (some o.marketIdx) (some ordIdx) m.vault) ∧
          stepIncreasePosition s ordIdx posIdx caller indexPrice feePool feeRecv = .ok s') ∨
       (∃ ordIdx posIdx caller feePool feeRecv payoutToEscrow,
          (∀ o m, s.orders ordIdx = some o → s.markets o.marketIdx = some m →
            DisjointAccounts s (some o.marketIdx) (some ordIdx) o.escrow ∧
            DisjointAccounts s (some o.marketIdx) (some ordIdx) m.vault) ∧
          stepDecreasePosition s ordIdx posIdx caller feePool feeRecv payoutToEscrow = .ok s') ∨
       (∃ ordIdx caller dstPk mintPk,
          (∀ o, s.orders ordIdx = some o →
            DisjointAccounts s none (some ordIdx) o.escrow ∧ DisjointAccounts s none (some ordIdx) dstPk) ∧
          stepCloseOrder s ordIdx caller dstPk mintPk = .ok s')) →
      GlobalInv s' := by
  intro s s' hInv hStep
  rcases hStep with h1 | h2 | h3 | h4
  · rcases h1 with ⟨_, _, _, _, _, _, _, hd1, hd2, hOk⟩; exact stepCreateOrder_preserves_inv hInv hd1 hd2 hOk
  · rcases h2 with ⟨_, _, _, _, _, _, hd, hOk⟩; exact stepIncreasePosition_preserves_inv hInv hd hOk
  · rcases h3 with ⟨_, _, _, _, _, _, hd, hOk⟩; exact stepDecreasePosition_preserves_inv hInv hd hOk
  · rcases h4 with ⟨_, _, _, _, hd, hOk⟩; exact stepCloseOrder_preserves_inv hInv hd hOk

end Solana.Protocols.GmxSolana.PerpsCpiSpec
