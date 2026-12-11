/-
  Solana/Protocols/SaveSolend/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Target Program: `So1endDq2YkqhipRh3WViPa8hdiSpxWy6z3Z6tMCpAo` (`FeatureSet.v2`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.SaveSolend.Global

namespace Solana.Protocols.SaveSolend.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.SaveSolend

def SOLEND_FEATURES : FeatureSet := FeatureSet.v2

/-- **Token Risk Theorem (`program/Cargo.toml:21`, `processor.rs:232, 3371-3445`)**:
    Save / Solend links `spl-token = "3.3.0"` (legacy SPL Token CPIs) and checks
    `lending_market.token_program_id == token_program_id.key` on every instruction,
    without enforcing `spl_token::id()` at `InitLendingMarket` (`processor.rs:208-239`).
    Markets initialized with legacy SPL Token and `freezeAuthority = none` achieve
    `RiskTier.tier0Safe`; if a Token-2022 mint with `TransferFee` or `PermanentDelegate`
    were ever attached, `spl_token::instruction::transfer` would lack transfer-fee accounting. -/
theorem solend_mint_risk_profile (m : Mint) :
    (m.programKind = .splToken → m.freezeAuthority = none →
      RiskTier.ofProfile (classifyMint m) = .tier0Safe ∧ isSafeMint m) ∧
    (m.programKind = .token2022 → m.extensions.permanentDelegate.isSome = true →
      RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) := by
  constructor
  · intro hk hf
    have hT : RiskTier.ofProfile (classifyMint m) = .tier0Safe := by
      simp [RiskTier.ofProfile, classifyMint, hk, hf]
    exact ⟨hT, tier0_implies_isSafeMint _ hT⟩
  · intro hk hpd
    simp [RiskTier.ofProfile, classifyMint, hk, hpd]

/-- **CPI Spec 1 (`DepositReserveLiquidity`)**: preserves `GlobalInv`, increases
    `actualVaultBalance` by `liqAmt`, leaves `borrowedAmount` unchanged, and marks reserve stale. -/
theorem cpi_deposit_liquidity_spec {w w' : SolendWorld} {liqAmt : Nat} {srcEq : Bool}
    (hInv : GlobalInv w) (hOk : stepDepositLiquidity w liqAmt srcEq = .ok w') :
    GlobalInv w' ∧
    w'.actualVaultBalance = w.actualVaultBalance + liqAmt ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w'.reserve.isStale = true := by
  have ⟨hG, hV⟩ := stepDepositLiquidity_preserves_inv hInv hOk
  unfold stepDepositLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hV, rfl, rfl⟩

/-- **CPI Spec 2 (`RedeemReserveCollateral`)**: preserves `GlobalInv`, burns `collAmt` cTokens,
    leaves `borrowedAmount` unchanged, and marks reserve stale. -/
theorem cpi_redeem_collateral_spec {w w' : SolendWorld} {collAmt : Nat} {dstEq : Bool}
    (hInv : GlobalInv w) (hOk : stepRedeemCollateral w collAmt dstEq = .ok w') :
    GlobalInv w' ∧
    w'.reserve.collateralMintSupply = w.reserve.collateralMintSupply - collAmt ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w'.reserve.isStale = true := by
  have ⟨hG, hC⟩ := stepRedeemCollateral_preserves_inv hInv hOk
  unfold stepRedeemCollateral at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hC, rfl, rfl⟩

/-- **CPI Spec 3 (`RedeemFees`)**: preserves `GlobalInv` and keeps `totalSupply` invariant. -/
theorem cpi_redeem_fees_spec {w w' : SolendWorld}
    (hInv : GlobalInv w) (hOk : stepRedeemFees w = .ok w') :
    GlobalInv w' ∧
    w'.reserve.totalSupply = w.reserve.totalSupply ∧
    w'.reserve.isStale = true := by
  have ⟨hG, hT⟩ := stepRedeemFees_preserves_inv hInv hOk
  unfold stepRedeemFees at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  exact ⟨hG, hT, rfl⟩

/-- **CPI Spec 4 (`FlashBorrowReserveLiquidity` / `FlashRepayReserveLiquidity` Atomicity)**:
    Both instructions forbid CPI (`isCpi = false`), require a unique matching repay,
    preserve `GlobalInv`, and restore `availableAmount`, `borrowedAmount`, and `actualVaultBalance`. -/
theorem cpi_flashloan_atomicity_spec {w w1 w2 : SolendWorld}
    {liqAmt borrowIdx currentIdx : Nat} {dstEq isCpi1 foundRepay srcEq isCpi2 : Bool}
    (hInv : GlobalInv w)
    (hB : stepFlashBorrow w liqAmt dstEq isCpi1 foundRepay = .ok w1)
    (hR : stepFlashRepay w1 liqAmt borrowIdx currentIdx srcEq isCpi2 = .ok w2) :
    GlobalInv w2 ∧
    isCpi1 = false ∧ foundRepay = true ∧ isCpi2 = false ∧
    w2.reserve.availableAmount = w.reserve.availableAmount ∧
    w2.reserve.borrowedAmount = w.reserve.borrowedAmount ∧
    w2.actualVaultBalance = w.actualVaultBalance :=
  flashloan_pair_atomicity hInv hB hR

/-- **CPI Spec 5 (`ForgiveDebt`)**: requires market owner signer, empty deposits, preserves
    `GlobalInv`, and enforces `totalSupply' ≥ collateralMintSupply * 1 / 100`. -/
theorem cpi_forgive_debt_spec {w w' : SolendWorld} {reqAmt : Nat} {isOwner : Bool}
    (hInv : GlobalInv w) (hOk : stepForgiveDebt w reqAmt isOwner = .ok w') :
    GlobalInv w' ∧
    isOwner = true ∧
    w'.reserve.totalSupply ≥ (w'.reserve.collateralMintSupply * MIN_CTOKEN_RATIO_PCT) / 100 := by
  have ⟨hG, hF⟩ := stepForgiveDebt_preserves_inv hInv hOk
  unfold stepForgiveDebt at hOk
  obtain ⟨hOwn, _⟩ := ite_err_eq_ok hOk
  have hOwn' : isOwner = true := by cases isOwner <;> simp_all
  exact ⟨hG, hOwn', hF⟩

/-- **CPI Spec 6 (`LiquidateObligation` — Requires Distinct Reserves Precondition)**:
    Safe liquidation of `GlobalInv` + exact vault backing requires `sameReserve = false`
    (when `sameReserve = true`, see `counterexample_liquidate_same_reserve_clobber` in `Global.lean`). -/
theorem cpi_liquidate_distinct_spec {w w' : SolendWorld}
    {repayAmt settleAmt withdrawAmt : Nat} (hInv : GlobalInv w)
    (hExact : w.actualVaultBalance = w.reserve.availableAmount)
    (hSettle : settleAmt ≤ repayAmt)
    (hOk : stepLiquidateVerbatim w repayAmt settleAmt withdrawAmt false = .ok w') :
    GlobalInv w' ∧
    (w.obligation.borrowedValue ≥ w.obligation.unhealthyBorrowValue ∨
     w.obligation.closeable = true) ∧
    w'.actualVaultBalance = w'.reserve.availableAmount ∧
    w'.reserve.borrowedAmount = w.reserve.borrowedAmount - settleAmt :=
  stepLiquidate_distinct_reserves_safe hInv hExact hSettle hOk

end Solana.Protocols.SaveSolend.CpiSpec
