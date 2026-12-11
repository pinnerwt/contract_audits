/-
  Solana/Protocols/UxdProtocol/Global.lean — Formal Security Verification of UXD Protocol
  Program: `uxd` (v8.3.0, Anchor 0.26.0, classic SPL Token, `[profile.release] overflow-checks = true`)
  Findings proved as concrete Lean 4 counterexamples:
    1. CRITICAL (Law I): `exchange_liquidity_with_credix_lp_depository.rs:123-180` —
       Permissionless share exchange prices Credix LP shares by
       `available_shares * collateral_amount / redeemable_amount_under_management` instead of Credix NAV,
       allowing any unprivileged attacker to steal 100% of uncollected yield and accrued fees.
    2. HIGH (Law III): `mint.rs:402, 439` & `redeem.rs:400` —
       Router `into_mint_with_mercurial_vault_depository_context`, `into_mint_with_credix_lp_depository_context`,
       and `into_redeem_from_mercurial_vault_depository_context` pass `mercurial_vault_program` /
       `credix_program` as `cpi_program` instead of `uxd_program`, unconditionally reverting router CPIs.
    3. MEDIUM (Outflow Bypass): `redeem_from_credix_lp_depository.rs:29-36` —
       Omits `authority: Signer`, bypassing `controller.outflow_limit_per_epoch` and `redeem_fn: None`.
    4. LOW/MEDIUM (Div-by-Zero DoS): `initialize_controller.rs:93`, `edit_controller.rs:161-169`,
       `redeem.rs:196-202` — `slots_per_epoch` defaults to 0 and is unvalidated, causing `checked_div` failure.
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.UxdProtocol
open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples
def BPS_POWER : Nat := 10000
def UXD_PROGRAM_ID : Pubkey := 100
def MERCURIAL_VAULT_PROGRAM_ID : Pubkey := 200
def CREDIX_PROGRAM_ID : Pubkey := 300
def IDENTITY_VAULT_KEY : Pubkey := 1001
def MERCURIAL_VAULT_KEY : Pubkey := 1002
def CREDIX_VAULT_KEY : Pubkey := 1003
inductive UxdError where
  | programFrozen | invalidCollateralAmount | invalidRedeemableAmount
  | insufficientCollateral | insufficientRedeemable | mathOverflow
  | maximumOutflowAmount | invalidProgramId
  deriving DecidableEq, Repr
abbrev UxdResult (α : Type) := Except UxdError α
private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {b : Except ε α} {v : α}
    (h : (if c then .error e else b) = .ok v) : ¬c ∧ b = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩
/-! ### Part 1: Fee & Share Conversion Math (1:1 Verbatim) -/
/-- `utils/math/compute_amount_less_fraction_floor.rs:6-27` & `utils/calculate_amount_less_fees.rs:6-10`. -/
def calculateAmountLessFees (amount feeBps : Nat) : UxdResult Nat :=
  if feeBps > BPS_POWER then .error .mathOverflow
  else .ok ((amount * (BPS_POWER - feeBps)) / BPS_POWER)
/-- `utils/math/compute_shares_amount_for_value_floor.rs:6-27`. -/
def computeSharesForValueFloor (value totalSupply totalValue : Nat) : UxdResult Nat :=
  if value = 0 then .ok 0
  else if totalSupply = 0 ∨ totalValue = 0 then .error .mathOverflow
  else .ok ((value * totalSupply) / totalValue)
/-- `utils/math/compute_value_for_shares_amount_floor.rs:6-25`. -/
def computeValueForSharesFloor (shares totalSupply totalValue : Nat) : UxdResult Nat :=
  if shares = 0 then .ok 0
  else if totalSupply = 0 ∨ totalValue = 0 then .error .mathOverflow
  else .ok ((shares * totalValue) / totalSupply)
private theorem fee_mul_div_le (amt fee : Nat) : (amt * (BPS_POWER - fee)) / BPS_POWER ≤ amt := by
  calc (amt * (BPS_POWER - fee)) / BPS_POWER
      ≤ (amt * BPS_POWER) / BPS_POWER := Nat.div_le_div_right (Nat.mul_le_mul_left amt (Nat.sub_le _ _))
    _ = amt := Nat.mul_div_cancel amt (by decide : 0 < BPS_POWER)
theorem calculateAmountLessFees_le {amount feeBps res : Nat}
    (hOk : calculateAmountLessFees amount feeBps = .ok res) : res ≤ amount := by
  unfold calculateAmountLessFees at hOk
  have ⟨_, hEq⟩ := ite_err_eq_ok hOk; injection hEq with hEq; subst hEq; exact fee_mul_div_le amount feeBps
theorem roundtrip_value_for_shares_le {v S V shares val : Nat}
    (hS : computeSharesForValueFloor v S V = .ok shares)
    (hV : computeValueForSharesFloor shares S V = .ok val) : val ≤ v := by
  unfold computeSharesForValueFloor at hS
  by_cases hv : v = 0
  · simp [hv] at hS; subst hS; unfold computeValueForSharesFloor at hV; simp at hV; omega
  · simp [hv] at hS
    have ⟨hNe, hShEq⟩ := ite_err_eq_ok hS; injection hShEq with hShEq; subst hShEq
    have hSPos : 0 < S := by omega
    unfold computeValueForSharesFloor at hV
    by_cases hSh0 : v * S / V = 0
    · simp [hSh0] at hV; omega
    · simp [hSh0] at hV
      have ⟨_, hValEq⟩ := ite_err_eq_ok hV; injection hValEq with hValEq; subst hValEq
      calc ((v * S / V) * V) / S
          ≤ (v * S) / S := Nat.div_le_div_right (Nat.div_mul_le_self (v * S) V)
        _ = v := Nat.mul_div_cancel v hSPos
/-! ### Part 2: Counterexample 1 (CRITICAL — Law I Violation in `exchange_liquidity_with_credix_lp_depository.rs`) -/
structure CredixExchangeState where
  isFrozen : Bool
  (identityCollateral identityRedeemable credixRedeemable credixDepositoryShares
   credixTotalSupply credixTotalValue userCollateral userShares : Nat)
  deriving DecidableEq, Repr
def exchangeUserNetValue (s : CredixExchangeState) : Nat :=
  s.userCollateral + (s.userShares * s.credixTotalValue) / s.credixTotalSupply
/-- Verbatim model of `exchange_liquidity_with_credix_lp_depository.rs:105-292`. -/
def exchangeLiquidityBuggy (s : CredixExchangeState) (collateralAmount : Nat) :
    UxdResult CredixExchangeState :=
  if s.isFrozen = true ∨ s.credixRedeemable = 0 ∨ s.userCollateral < collateralAmount ∨
      s.credixRedeemable < collateralAmount then .error .mathOverflow
  else
    let exchangedShares := (s.credixDepositoryShares * collateralAmount) / s.credixRedeemable
    if exchangedShares = 0 ∨ s.credixDepositoryShares < exchangedShares then .error .invalidCollateralAmount
    else .ok { s with
      identityCollateral := s.identityCollateral + collateralAmount,
      identityRedeemable := s.identityRedeemable + collateralAmount,
      credixRedeemable := s.credixRedeemable - collateralAmount,
      credixDepositoryShares := s.credixDepositoryShares - exchangedShares,
      userCollateral := s.userCollateral - collateralAmount,
      userShares := s.userShares + exchangedShares }
/-- **COUNTEREXAMPLE 1 (CRITICAL — Law I `NoRiskFreeExtraction` Violation)**:
    Unprivileged attacker pays `1_000_000` USDC and receives 100% of Credix LP shares worth
    `1_100_000` USDC, stealing `100_000` USDC (100% of uncollected yield & accrued fees). -/
theorem counterexample_exchange_liquidity_steals_yield :
    let s0 : CredixExchangeState := {
      isFrozen := false, identityCollateral := 0, identityRedeemable := 0,
      credixRedeemable := 1000000, credixDepositoryShares := 1000000,
      credixTotalSupply := 1000000, credixTotalValue := 1100000,
      userCollateral := 1000000, userShares := 0 }
    ∃ s1, exchangeLiquidityBuggy s0 1000000 = .ok s1 ∧
      exchangeUserNetValue s1 = 1100000 ∧ exchangeUserNetValue s0 = 1000000 ∧
      exchangeUserNetValue s1 > exchangeUserNetValue s0 := by
  refine ⟨{
    isFrozen := false, identityCollateral := 1000000, identityRedeemable := 1000000,
    credixRedeemable := 0, credixDepositoryShares := 0,
    credixTotalSupply := 1000000, credixTotalValue := 1100000,
    userCollateral := 0, userShares := 1000000 }, rfl, rfl, rfl, by decide⟩
/-- Fixed NAV-priced exchange: `exchangedShares = floor(collateralAmount * totalSupply / totalValue)`. -/
def exchangeLiquidityNavFixed (s : CredixExchangeState) (collateralAmount : Nat) :
    UxdResult CredixExchangeState :=
  if s.isFrozen = true ∨ s.credixTotalValue = 0 ∨ s.credixTotalSupply = 0 ∨
      s.userCollateral < collateralAmount ∨ s.credixRedeemable < collateralAmount then .error .mathOverflow
  else
    let exchangedShares := (collateralAmount * s.credixTotalSupply) / s.credixTotalValue
    if exchangedShares = 0 ∨ s.credixDepositoryShares < exchangedShares then .error .invalidCollateralAmount
    else .ok { s with
      identityCollateral := s.identityCollateral + collateralAmount,
      identityRedeemable := s.identityRedeemable + collateralAmount,
      credixRedeemable := s.credixRedeemable - collateralAmount,
      credixDepositoryShares := s.credixDepositoryShares - exchangedShares,
      userCollateral := s.userCollateral - collateralAmount,
      userShares := s.userShares + exchangedShares }
theorem fixed_exchange_liquidity_no_gain {s s' : CredixExchangeState} {amt : Nat}
    (hSh0 : s.userShares = 0) (hOk : exchangeLiquidityNavFixed s amt = .ok s') :
    exchangeUserNetValue s' ≤ exchangeUserNetValue s := by
  unfold exchangeLiquidityNavFixed at hOk
  have ⟨h1, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hEq⟩ := ite_err_eq_ok hOk
  injection hEq with hEq; subst hEq; unfold exchangeUserNetValue
  simp only [hSh0, Nat.zero_mul, Nat.zero_div, Nat.add_zero, Nat.zero_add]
  have hSupPos : 0 < s.credixTotalSupply := by omega
  have hShareVal : ((amt * s.credixTotalSupply) / s.credixTotalValue) * s.credixTotalValue /
      s.credixTotalSupply ≤ amt := by
    calc ((amt * s.credixTotalSupply) / s.credixTotalValue) * s.credixTotalValue / s.credixTotalSupply
        ≤ (amt * s.credixTotalSupply) / s.credixTotalSupply :=
          Nat.div_le_div_right (Nat.div_mul_le_self (amt * s.credixTotalSupply) s.credixTotalValue)
      _ = amt := Nat.mul_div_cancel amt hSupPos
  omega
/-! ### Part 3: Counterexample 2 (HIGH — Law III Violation: Wrong `cpi_program` in `mint.rs:402,439` & `redeem.rs:400`) -/
inductive RouterTargetIx where
  | mintIdentity | mintMercurial | mintCredix | redeemIdentity | redeemMercurial
  deriving DecidableEq, Repr
/-- Exact `cpi_program` passed by `mint.rs:365, 402, 439` and `redeem.rs:363, 400`. -/
def routerCpiProgramActual : RouterTargetIx → Pubkey
  | .mintIdentity    => UXD_PROGRAM_ID             -- mint.rs:365 (OK)
  | .mintMercurial   => MERCURIAL_VAULT_PROGRAM_ID -- mint.rs:402 (BUG)
  | .mintCredix      => CREDIX_PROGRAM_ID          -- mint.rs:439 (BUG)
  | .redeemIdentity  => UXD_PROGRAM_ID             -- redeem.rs:363 (OK)
  | .redeemMercurial => MERCURIAL_VAULT_PROGRAM_ID -- redeem.rs:400 (BUG)
def dispatchUxdSelfCpi (cpiProgram : Pubkey) (_ix : RouterTargetIx) (amount : Nat) : UxdResult Nat :=
  if amount = 0 then .ok 0 else if cpiProgram ≠ UXD_PROGRAM_ID then .error .invalidProgramId else .ok amount
theorem counterexample_router_cpi_program_mismatch_dos (amount : Nat) (hPos : 0 < amount) :
    dispatchUxdSelfCpi (routerCpiProgramActual .mintMercurial) .mintMercurial amount = .error .invalidProgramId ∧
    dispatchUxdSelfCpi (routerCpiProgramActual .mintCredix) .mintCredix amount = .error .invalidProgramId ∧
    dispatchUxdSelfCpi (routerCpiProgramActual .redeemMercurial) .redeemMercurial amount = .error .invalidProgramId := by
  have hNe0 : amount ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> simp [dispatchUxdSelfCpi, routerCpiProgramActual, hNe0,
    UXD_PROGRAM_ID, MERCURIAL_VAULT_PROGRAM_ID, CREDIX_PROGRAM_ID]
/-! ### Part 4: Counterexample 3 & 4 (Outflow Rate-Limit Bypass & `slots_per_epoch = 0` DoS) -/
/-- Exact outflow check from `redeem.rs:176-220`. -/
def routerOutflowCheck (circulatingSupply outflowLimitAmt outflowLimitBps slotsPerEpoch
    epochOutflow lastSlot currentSlot redeemAmt : Nat) : UxdResult Nat :=
  if slotsPerEpoch = 0 ∨ currentSlot < lastSlot then .error .mathOverflow
  else
    let limit := max outflowLimitAmt ((circulatingSupply * outflowLimitBps) / BPS_POWER)
    let unlocked := (min (currentSlot - lastSlot) slotsPerEpoch * limit) / slotsPerEpoch
    let newOutflow := (epochOutflow - unlocked) + redeemAmt
    if newOutflow > limit then .error .maximumOutflowAmount else .ok newOutflow
/-- `redeem_from_credix_lp_depository.rs:29-36` has NO `authority` signer check and NO outflow check. -/
def directCredixRedeemCheck (isFrozen : Bool) (userUxd redeemAmt credixLiquidity : Nat) : UxdResult Nat :=
  if isFrozen = true ∨ redeemAmt = 0 ∨ userUxd < redeemAmt ∨ credixLiquidity < redeemAmt then
    .error .invalidRedeemableAmount
  else .ok redeemAmt
theorem counterexample_credix_redeem_bypasses_outflow_limit :
    routerOutflowCheck 1000000 100000 500 1000 0 100 100 500000 = .error .maximumOutflowAmount ∧
    directCredixRedeemCheck false 500000 500000 1000000 = .ok 500000 := ⟨rfl, rfl⟩
theorem counterexample_zero_slots_per_epoch_bricks_redeem (supply limitAmt limitBps outf lSlot cSlot amt : Nat) :
    routerOutflowCheck supply limitAmt limitBps 0 outf lSlot cSlot amt = .error .mathOverflow := by
  simp [routerOutflowCheck]
/-! ### Part 5: Remediated Core Protocol Ecosystem & All 3 Universal First-Principles Laws -/
structure UxdState where
  (isFrozen identityMintDisabled mercurialMintDisabled credixMintDisabled : Bool)
  (globalSupplyCap circulatingSupply identityVaultBal identityRedeemable identityCap
   mercurialVaultVal mercurialRedeemable mercurialCap mercurialMintFeeBps mercurialRedeemFeeBps
   credixVaultVal credixRedeemable credixCap credixMintFeeBps slotsPerEpoch : Nat)
  (userCollateral userUxd : Pubkey → Nat)
  deriving Inhabited
inductive UxdAction where
  | mintIdentity (user : Pubkey) (amount : Nat)
  | redeemIdentity (user : Pubkey) (amount : Nat)
  | mintMercurial (user : Pubkey) (amount : Nat)
  | redeemMercurial (user : Pubkey) (amount : Nat)
  | mintCredix (user : Pubkey) (amount : Nat)
  | collectMercurialProfits (beneficiary : Pubkey)
  | collectCredixProfits (beneficiary : Pubkey)
  | accrueYield (mercurialYield credixYield : Nat)
  | freeze (flag : Bool)
  deriving DecidableEq, Repr
def UxdAction.isPermissionless : UxdAction → Prop
  | .mintIdentity _ _ | .redeemIdentity _ _ | .mintMercurial _ _
  | .redeemMercurial _ _ | .mintCredix _ _ => True
  | .collectMercurialProfits _ | .collectCredixProfits _ | .accrueYield _ _ | .freeze _ => False
def updateBal (f : Pubkey → Nat) (k : Pubkey) (v : Nat) : Pubkey → Nat :=
  fun x => if x = k then v else f x
def uxdStep (s : UxdState) : UxdAction → RuntimeResult UxdState
  | .mintIdentity user amt =>
      if s.isFrozen = true ∨ s.identityMintDisabled = true ∨ amt = 0 ∨ s.userCollateral user < amt ∨
          s.circulatingSupply + amt > s.globalSupplyCap ∨ s.identityRedeemable + amt > s.identityCap then
        .error (.ProgramError 1)
      else .ok { s with
        circulatingSupply := s.circulatingSupply + amt, identityVaultBal := s.identityVaultBal + amt,
        identityRedeemable := s.identityRedeemable + amt,
        userCollateral := updateBal s.userCollateral user (s.userCollateral user - amt),
        userUxd := updateBal s.userUxd user (s.userUxd user + amt) }
  | .redeemIdentity user amt =>
      if s.isFrozen = true ∨ amt = 0 ∨ s.slotsPerEpoch = 0 ∨ s.userUxd user < amt ∨
          s.identityRedeemable < amt ∨ s.identityVaultBal < amt then .error (.ProgramError 2)
      else .ok { s with
        circulatingSupply := s.circulatingSupply - amt, identityVaultBal := s.identityVaultBal - amt,
        identityRedeemable := s.identityRedeemable - amt,
        userCollateral := updateBal s.userCollateral user (s.userCollateral user + amt),
        userUxd := updateBal s.userUxd user (s.userUxd user - amt) }
  | .mintMercurial user amt =>
      let minted := (amt * (BPS_POWER - s.mercurialMintFeeBps)) / BPS_POWER
      if s.isFrozen = true ∨ s.mercurialMintDisabled = true ∨ amt = 0 ∨ s.mercurialMintFeeBps > BPS_POWER ∨
          minted = 0 ∨ s.userCollateral user < amt ∨ s.circulatingSupply + minted > s.globalSupplyCap ∨
          s.mercurialRedeemable + minted > s.mercurialCap then .error (.ProgramError 3)
      else .ok { s with
        circulatingSupply := s.circulatingSupply + minted, mercurialVaultVal := s.mercurialVaultVal + amt,
        mercurialRedeemable := s.mercurialRedeemable + minted,
        userCollateral := updateBal s.userCollateral user (s.userCollateral user - amt),
        userUxd := updateBal s.userUxd user (s.userUxd user + minted) }
  | .redeemMercurial user amt =>
      let outCol := (amt * (BPS_POWER - s.mercurialRedeemFeeBps)) / BPS_POWER
      if s.isFrozen = true ∨ amt = 0 ∨ s.slotsPerEpoch = 0 ∨ s.mercurialRedeemFeeBps > BPS_POWER ∨
          outCol = 0 ∨ s.userUxd user < amt ∨ s.mercurialRedeemable < amt ∨
          s.mercurialVaultVal < outCol then .error (.ProgramError 4)
      else .ok { s with
        circulatingSupply := s.circulatingSupply - amt, mercurialVaultVal := s.mercurialVaultVal - outCol,
        mercurialRedeemable := s.mercurialRedeemable - amt,
        userCollateral := updateBal s.userCollateral user (s.userCollateral user + outCol),
        userUxd := updateBal s.userUxd user (s.userUxd user - amt) }
  | .mintCredix user amt =>
      let minted := (amt * (BPS_POWER - s.credixMintFeeBps)) / BPS_POWER
      if s.isFrozen = true ∨ s.credixMintDisabled = true ∨ amt = 0 ∨ s.credixMintFeeBps > BPS_POWER ∨
          minted = 0 ∨ s.userCollateral user < amt ∨ s.circulatingSupply + minted > s.globalSupplyCap ∨
          s.credixRedeemable + minted > s.credixCap then .error (.ProgramError 5)
      else .ok { s with
        circulatingSupply := s.circulatingSupply + minted, credixVaultVal := s.credixVaultVal + amt,
        credixRedeemable := s.credixRedeemable + minted,
        userCollateral := updateBal s.userCollateral user (s.userCollateral user - amt),
        userUxd := updateBal s.userUxd user (s.userUxd user + minted) }
  | .collectMercurialProfits ben =>
      if s.isFrozen = true ∨ s.mercurialVaultVal ≤ s.mercurialRedeemable then .error (.ProgramError 6)
      else let p := s.mercurialVaultVal - s.mercurialRedeemable
        .ok { s with mercurialVaultVal := s.mercurialVaultVal - p,
                     userCollateral := updateBal s.userCollateral ben (s.userCollateral ben + p) }
  | .collectCredixProfits ben =>
      if s.isFrozen = true ∨ s.credixVaultVal ≤ s.credixRedeemable then .error (.ProgramError 7)
      else let p := s.credixVaultVal - s.credixRedeemable
        .ok { s with credixVaultVal := s.credixVaultVal - p,
                     userCollateral := updateBal s.userCollateral ben (s.userCollateral ben + p) }
  | .accrueYield mY cY =>
      .ok { s with mercurialVaultVal := s.mercurialVaultVal + mY, credixVaultVal := s.credixVaultVal + cY }
  | .freeze flag => .ok { s with isFrozen := flag }
def UxdInv (s : UxdState) : Prop :=
  s.identityVaultBal ≥ s.identityRedeemable ∧ s.mercurialVaultVal ≥ s.mercurialRedeemable ∧
  s.credixVaultVal ≥ s.credixRedeemable ∧
  s.circulatingSupply = s.identityRedeemable + s.mercurialRedeemable + s.credixRedeemable ∧
  s.slotsPerEpoch > 0
def uxdInit (s : UxdState) : Prop :=
  s.identityVaultBal = 0 ∧ s.identityRedeemable = 0 ∧ s.mercurialVaultVal = 0 ∧
  s.mercurialRedeemable = 0 ∧ s.credixVaultVal = 0 ∧ s.credixRedeemable = 0 ∧
  s.circulatingSupply = 0 ∧ s.slotsPerEpoch > 0
def uxdEco : DeFiEcosystem UxdState UxdAction := {
  sys := { init := uxdInit, step := uxdStep }
  isPermissionless := UxdAction.isPermissionless
  netValue := fun u s => s.userCollateral u + s.userUxd u
  vaultBal := fun s v =>
    if v = IDENTITY_VAULT_KEY then s.identityVaultBal
    else if v = MERCURIAL_VAULT_KEY then s.mercurialVaultVal
    else if v = CREDIX_VAULT_KEY then s.credixVaultVal else 0
  vaultLiabilities := fun s v =>
    if v = IDENTITY_VAULT_KEY then s.identityRedeemable
    else if v = MERCURIAL_VAULT_KEY then s.mercurialRedeemable
    else if v = CREDIX_VAULT_KEY then s.credixRedeemable else 0
  maturedClaim := fun u v s => if v = IDENTITY_VAULT_KEY then min (s.userUxd u) s.identityRedeemable else 0
  receivedValue := fun u s s' => s'.userCollateral u - s.userCollateral u
}
theorem uxdInv_of_init {s : UxdState} (h : uxdInit s) : UxdInv s := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨by omega, by omega, by omega, by omega, h8⟩
theorem uxdStep_preserves_inv {s s' : UxdState} {a : UxdAction}
    (hInv : UxdInv s) (hStep : uxdStep s a = .ok s') : UxdInv s' := by
  rcases hInv with ⟨hId, hMe, hCr, hSup, hSl⟩
  cases a with
  | mintIdentity u amt =>
      simp only [uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq; dsimp only [UxdInv]; exact ⟨by omega, hMe, hCr, by omega, hSl⟩
  | redeemIdentity u amt =>
      simp only [uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq; dsimp only [UxdInv]; exact ⟨by omega, hMe, hCr, by omega, hSl⟩
  | mintMercurial u amt =>
      simp only [uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      have hM := fee_mul_div_le amt s.mercurialMintFeeBps
      injection hEq with hEq; subst hEq; dsimp only [UxdInv]; exact ⟨hId, by omega, hCr, by omega, hSl⟩
  | redeemMercurial u amt =>
      simp only [uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      have hO := fee_mul_div_le amt s.mercurialRedeemFeeBps
      injection hEq with hEq; subst hEq; dsimp only [UxdInv]; exact ⟨hId, by omega, hCr, by omega, hSl⟩
  | mintCredix u amt =>
      simp only [uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      have hM := fee_mul_div_le amt s.credixMintFeeBps
      injection hEq with hEq; subst hEq; dsimp only [UxdInv]; exact ⟨hId, hMe, by omega, by omega, hSl⟩
  | collectMercurialProfits ben =>
      simp only [uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq; dsimp only [UxdInv]; exact ⟨hId, by omega, hCr, hSup, hSl⟩
  | collectCredixProfits ben =>
      simp only [uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq; dsimp only [UxdInv]; exact ⟨hId, hMe, by omega, hSup, hSl⟩
  | accrueYield mY cY =>
      simp only [uxdStep] at hStep; injection hStep with hEq; subst hEq
      dsimp only [UxdInv]; exact ⟨hId, by omega, by omega, hSup, hSl⟩
  | freeze flag =>
      simp only [uxdStep] at hStep; injection hStep with hEq; subst hEq
      dsimp only [UxdInv]; exact ⟨hId, hMe, hCr, hSup, hSl⟩
/-- **Law I (`NoRiskFreeExtraction`)**. -/
theorem uxd_law1_no_risk_free_extraction (attacker : Pubkey) :
    NoRiskFreeExtraction uxdEco attacker := by
  apply noRiskFreeExtraction_of_step uxdEco UxdInv attacker
    (inductive_invariant uxdEco.sys UxdInv (fun _ h => uxdInv_of_init h) (fun _ _ _ hi hs => uxdStep_preserves_inv hi hs))
    (fun _ _ _ hi hs => uxdStep_preserves_inv hi hs)
  intro s a s' _ hPerm hStep
  cases a with
  | mintIdentity u amt =>
      simp only [uxdEco, uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq; simp only [uxdEco, updateBal]
      by_cases hU : attacker = u <;> (simp only [hU, ↓reduceIte]; (try subst hU); omega)
  | redeemIdentity u amt =>
      simp only [uxdEco, uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq; simp only [uxdEco, updateBal]
      by_cases hU : attacker = u <;> (simp only [hU, ↓reduceIte]; (try subst hU); omega)
  | mintMercurial u amt =>
      simp only [uxdEco, uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      have hM := fee_mul_div_le amt s.mercurialMintFeeBps
      injection hEq with hEq; subst hEq; simp only [uxdEco, updateBal]
      by_cases hU : attacker = u <;> (simp only [hU, ↓reduceIte]; (try subst hU); omega)
  | redeemMercurial u amt =>
      simp only [uxdEco, uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      have hO := fee_mul_div_le amt s.mercurialRedeemFeeBps
      injection hEq with hEq; subst hEq; simp only [uxdEco, updateBal]
      by_cases hU : attacker = u <;> (simp only [hU, ↓reduceIte]; (try subst hU); omega)
  | mintCredix u amt =>
      simp only [uxdEco, uxdStep] at hStep; have ⟨hC, hEq⟩ := ite_err_eq_ok hStep
      have hM := fee_mul_div_le amt s.credixMintFeeBps
      injection hEq with hEq; subst hEq; simp only [uxdEco, updateBal]
      by_cases hU : attacker = u <;> (simp only [hU, ↓reduceIte]; (try subst hU); omega)
  | collectMercurialProfits _ | collectCredixProfits _ | accrueYield _ _ | freeze _ =>
      exact False.elim hPerm
/-- **Law II (`GlobalVaultSolvency`)**. -/
theorem uxd_law2_global_vault_solvency : GlobalVaultSolvency uxdEco := by
  apply globalVaultSolvency_of_inv uxdEco UxdInv
    (fun _ h => uxdInv_of_init h) (fun _ _ _ hi hs => uxdStep_preserves_inv hi hs)
  intro s v hInv; rcases hInv with ⟨hId, hMe, hCr, _, _⟩; simp only [uxdEco]
  split; · exact hId
  · split; · exact hMe
    · split; · exact hCr
      · exact Nat.le_refl 0
/-- **Law III (`VaultLiveness`)**. -/
theorem uxd_law3_vault_liveness : VaultLiveness uxdEco (fun s => s.isFrozen = false) := by
  apply vaultLiveness_of_inv uxdEco UxdInv (fun s => s.isFrozen = false)
    (fun _ h => uxdInv_of_init h) (fun _ _ _ hi hs => uxdStep_preserves_inv hi hs)
  intro s u v hInv hUnp hPos; rcases hInv with ⟨hId, _, _, _, hSl⟩
  simp only [uxdEco] at hPos ⊢
  by_cases hv : v = IDENTITY_VAULT_KEY
  · simp only [hv, ↓reduceIte] at hPos ⊢
    let claim := min (s.userUxd u) s.identityRedeemable
    have hPosC : 0 < claim := hPos
    have hLeU : claim ≤ s.userUxd u := Nat.min_le_left _ _
    have hLeId : claim ≤ s.identityRedeemable := Nat.min_le_right _ _
    have hLeVault : claim ≤ s.identityVaultBal := Nat.le_trans hLeId hId
    let s' : UxdState := { s with
      circulatingSupply := s.circulatingSupply - claim,
      identityVaultBal := s.identityVaultBal - claim, identityRedeemable := s.identityRedeemable - claim,
      userCollateral := updateBal s.userCollateral u (s.userCollateral u + claim),
      userUxd := updateBal s.userUxd u (s.userUxd u - claim) }
    refine ⟨.redeemIdentity u claim, s', trivial, ?_, ?_⟩
    · show uxdStep s (.redeemIdentity u claim) = .ok s'
      unfold uxdStep
      have h1 : ¬(s.isFrozen = true ∨ claim = 0 ∨ s.slotsPerEpoch = 0 ∨
          s.userUxd u < claim ∨ s.identityRedeemable < claim ∨ s.identityVaultBal < claim) := by
        simp [hUnp]; omega
      simp [h1, s']
    · show s'.userCollateral u - s.userCollateral u ≥ claim
      simp only [s', updateBal, ↓reduceIte]; omega
  · simp [hv] at hPos
end Solana.Protocols.UxdProtocol
