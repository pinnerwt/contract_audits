/-
  Solana/Protocols/KaminoLend/Global.lean — Formal Verification of Kamino Lend (`klend`)
  Program: `KLend2g3cP87fffoy8q1mQqGKjrxjC8boSyAYavgmjD` (`overflow-checks = true`)
  Source:  `/home/pgi/trading/audits/kamino-lend/programs/klend/src/`
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.KaminoLend

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk
def U64_MAX : Nat := 18446744073709551615
def FULL_BPS : Nat := 10000
def BAD_DEBT_LTV_BPS : Nat := 10000
def NEAR_BAD_DEBT_LTV_BPS : Nat := 9900
def PROGRAM_VERSION : Nat := 1

theorem ite_err_eq_ok {α : Type} {P : Prop} [Decidable P] {e : RuntimeError}
    {k : RuntimeResult α} {v : α}
    (h : (if P then Except.error e else k) = Except.ok v) : ¬P ∧ k = Except.ok v := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

def divCeil (a b : Nat) : Nat := if b = 0 then 0 else (a + b - 1) / b

theorem divCeil_mul_ge {a b : Nat} (hb : b > 0) : divCeil a b * b ≥ a := by
  have hne : b ≠ 0 := Nat.ne_of_gt hb
  simp only [divCeil, hne, ↓reduceIte]
  have h1 := Nat.div_add_mod (a + b - 1) b; have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1; omega

/-! ### 1. `CollateralExchangeRate` Rounding (`state/reserve.rs:1573-1737`) -/

def liquidityToCollateral (liqAmount totalLiq collSupply : Nat) : Nat :=
  if collSupply = 0 ∨ totalLiq = 0 then liqAmount else (liqAmount * collSupply) / totalLiq

def collateralToLiquidity (collAmount totalLiq collSupply : Nat) : Nat :=
  if collSupply = 0 ∨ totalLiq = 0 then collAmount else (collAmount * totalLiq) / collSupply

def collateralToLiquidityCeil (collAmount totalLiq collSupply : Nat) : Nat :=
  if collSupply = 0 ∨ totalLiq = 0 then collAmount else divCeil (collAmount * totalLiq) collSupply

/-- Exchange rate `L / S` is monotonically non-decreasing on deposit (`reserve.rs:526-550`). -/
theorem deposit_exchange_rate_monotone {L S c : Nat} (hL : L > 0) (hS : S > 0) :
    (L + collateralToLiquidityCeil c L S) * S ≥ L * (S + c) := by
  have hne : ¬(S = 0 ∨ L = 0) := by omega
  simp only [collateralToLiquidityCeil, hne, ↓reduceIte]
  have hceil : divCeil (c * L) S * S ≥ c * L := divCeil_mul_ge hS
  have h1 : (L + divCeil (c * L) S) * S = L * S + divCeil (c * L) S * S := Nat.add_mul _ _ _
  have h2 : L * (S + c) = L * S + c * L := by rw [Nat.mul_add, Nat.mul_comm L c]
  omega

/-- Exchange rate `L / S` is monotonically non-decreasing on redeem (`reserve.rs:565-585`). -/
theorem redeem_exchange_rate_monotone {L S c : Nat} (hL : L > 0) (hS : S > 0) (hc : c ≤ S) :
    (L - collateralToLiquidity c L S) * S ≥ L * (S - c) := by
  have hne : ¬(S = 0 ∨ L = 0) := by omega
  simp only [collateralToLiquidity, hne, ↓reduceIte]
  have hfl : (c * L) / S * S ≤ c * L := Nat.div_mul_le_self (c * L) S
  have h1 : (L - (c * L) / S) * S = L * S - (c * L) / S * S := Nat.sub_mul _ _ _
  have h2 : L * (S - c) = L * S - c * L := by rw [Nat.mul_sub, Nat.mul_comm L c]
  have h3 : c * L ≤ L * S := by rw [Nat.mul_comm c L]; exact Nat.mul_le_mul_left L hc
  omega

/-- Zero Round-Trip Profit (`reserve.rs:526-585`): deposit `ceil(c*L/S)` then redeem `c` yields `≤ L_in`. -/
theorem deposit_redeem_zero_roundtrip_profit {L S c : Nat} (hL : L > 0) (hS : S > 0) :
    let L_in := collateralToLiquidityCeil c L S
    collateralToLiquidity c (L + L_in) (S + c) ≤ L_in := by
  intro L_in
  have hne1 : ¬(S = 0 ∨ L = 0) := by omega
  have hne2 : ¬(S + c = 0 ∨ L + L_in = 0) := by omega
  simp only [collateralToLiquidity, hne2, ↓reduceIte]
  have hceil : L_in * S ≥ c * L := by
    dsimp only [L_in, collateralToLiquidityCeil]
    simp only [hne1, ↓reduceIte]; exact divCeil_mul_ge hS
  have hnum : c * (L + L_in) ≤ (S + c) * L_in := by
    have h1 : c * (L + L_in) = c * L + c * L_in := Nat.mul_add _ _ _
    have h2 : (S + c) * L_in = L_in * S + c * L_in := by rw [Nat.add_mul, Nat.mul_comm S L_in]
    omega
  exact Nat.div_le_of_le_mul hnum

/-! ### 2. Liquidation Bonus & Token-2022 Checks (`liquidation_operations.rs`, `constraints.rs`) -/

def calcLiquidationBonusBps
    (minReserveBonusBps maxBonusBps badDebtBonusBps maxAllowedLtvBps userLtvBps userNoBfLtvBps : Nat)
    : Nat :=
  if userNoBfLtvBps ≥ NEAR_BAD_DEBT_LTV_BPS then
    if userNoBfLtvBps < BAD_DEBT_LTV_BPS then max badDebtBonusBps (BAD_DEBT_LTV_BPS - userNoBfLtvBps)
    else badDebtBonusBps
  else
    let collaredBonus := min (max minReserveBonusBps (userLtvBps - maxAllowedLtvBps)) maxBonusBps
    min collaredBonus (BAD_DEBT_LTV_BPS - userNoBfLtvBps)

/-- `liquidation_operations.rs:434-436`: solvent liquidation bonus NEVER causes bad debt (`≤ 10000` bps). -/
theorem liquidation_bonus_never_causes_bad_debt
    (minB maxB badB maxLtv userLtv noBfLtv : Nat) (hSolvent : noBfLtv < NEAR_BAD_DEBT_LTV_BPS) :
    let bonus := calcLiquidationBonusBps minB maxB badB maxLtv userLtv noBfLtv
    noBfLtv + bonus ≤ BAD_DEBT_LTV_BPS ∧ bonus ≤ maxB := by
  simp only [calcLiquidationBonusBps, NEAR_BAD_DEBT_LTV_BPS, BAD_DEBT_LTV_BPS] at *
  have hnot : ¬(noBfLtv ≥ 9900) := by omega
  simp only [hnot, ↓reduceIte]; constructor <;> omega

/-- `utils/constraints.rs:83-162`: blocks `feeBps ≠ 0`, `TransferHook`, `NonTransferable`;
    ALLOWS `PermanentDelegate` (line 47) & `DefaultAccountState::Frozen` (line 142)! -/
def checkSupportedLiquidityMint (m : Mint) : Bool :=
  match m.programKind with
  | .splToken => true
  | .token2022 =>
    let feeOk := match m.extensions.transferFee with
      | none => true
      | some cfg => cfg.feeBps == 0
    feeOk && m.extensions.transferHook.isNone && !m.extensions.nonTransferable

/-! ### 3. State, `GlobalInv`, and Post-Transfer Vault Check (`lending_checks.rs:485-539`) -/

structure ReserveState where
  version           : Nat
  availableAmount   : Nat
  borrowedAmount    : Nat
  protocolFees      : Nat
  referrerFees      : Nat
  pendingRefFees    : Nat
  collateralSupply  : Nat
  cumulativeRateBps : Nat
  depositLimit      : Nat
  protocolTakeBps   : Nat
  referralRateBps   : Nat
  emergencyMode     : Bool
  deriving DecidableEq, Repr

def ReserveState.totalFees (r : ReserveState) : Nat :=
  r.protocolFees + r.referrerFees + r.pendingRefFees

def ReserveState.totalSupply (r : ReserveState) : Nat :=
  r.availableAmount + r.borrowedAmount - r.totalFees

structure ObligationState where
  adjDebtValue       : Nat
  allowedBorrowValue : Nat
  unhealthyBorrowVal : Nat
  depositedColl      : Nat
  borrowedAmt        : Nat
  deriving DecidableEq, Repr

structure KlendWorld where
  reserve      : ReserveState
  obligation   : ObligationState
  vaultBalance : Nat
  liqMintInfo  : Mint
  collMintInfo : Mint
  deriving DecidableEq, Repr

def GlobalInv (w : KlendWorld) : Prop :=
  w.reserve.availableAmount + w.reserve.borrowedAmount ≥ w.reserve.totalFees ∧
  w.vaultBalance ≥ w.reserve.availableAmount ∧
  w.reserve.cumulativeRateBps ≥ FULL_BPS ∧
  w.reserve.protocolTakeBps ≤ FULL_BPS ∧
  w.reserve.referralRateBps ≤ FULL_BPS ∧
  w.collMintInfo.programKind = .splToken ∧
  w.collMintInfo.freezeAuthority = none ∧
  checkSupportedLiquidityMint w.liqMintInfo = true ∧
  w.obligation.depositedColl ≤ w.reserve.collateralSupply ∧
  w.obligation.borrowedAmt ≤ w.reserve.borrowedAmount

def postTransferVaultCheck (initVault initAvail finalVault finalAvail : Nat)
    (isAdd : Bool) (delta : Nat) : Bool :=
  if initVault < initAvail ∨ finalVault < finalAvail then false
  else if initVault - initAvail ≠ finalVault - finalAvail then false
  else if isAdd then finalVault == initVault + delta && finalAvail == initAvail + delta
  else initVault ≥ delta && initAvail ≥ delta &&
       finalVault == initVault - delta && finalAvail == initAvail - delta

/-! ### 4. Core Protocol Instructions (1:1 Translation) -/

def stepDepositLiquidity (w : KlendWorld) (liqAmount : Nat) : RuntimeResult KlendWorld :=
  if liqAmount = 0 then .error (.ProgramError 6001)
  else if w.reserve.emergencyMode = true ∨ w.reserve.version ≠ PROGRAM_VERSION then .error (.ProgramError 6002)
  else if checkSupportedLiquidityMint w.liqMintInfo = false then .error (.ProgramError 6003)
  else
    let L := w.reserve.totalSupply; let S := w.reserve.collateralSupply
    let collMinted := liquidityToCollateral liqAmount L S
    let liqToDeposit := collateralToLiquidityCeil collMinted L S
    if liqToDeposit > liqAmount then .error (.ProgramError 6004)
    else if L + liqToDeposit > w.reserve.depositLimit then .error (.ProgramError 6005)
    else if w.reserve.availableAmount + liqToDeposit > U64_MAX ∨ S + collMinted > U64_MAX then .error (.ProgramError 6006)
    else
      let newAvail := w.reserve.availableAmount + liqToDeposit
      let newVault := w.vaultBalance + liqToDeposit
      if postTransferVaultCheck w.vaultBalance w.reserve.availableAmount newVault newAvail true liqToDeposit = false
      then .error (.ProgramError 6007)
      else .ok { w with
        reserve := { w.reserve with availableAmount := newAvail, collateralSupply := S + collMinted }
        vaultBalance := newVault }

def stepRedeemCollateral (w : KlendWorld) (collAmount : Nat) : RuntimeResult KlendWorld :=
  if collAmount = 0 then .error (.ProgramError 6001)
  else if w.reserve.emergencyMode = true ∨ w.reserve.version ≠ PROGRAM_VERSION then .error (.ProgramError 6002)
  else if checkSupportedLiquidityMint w.liqMintInfo = false then .error (.ProgramError 6003)
  else
    let L := w.reserve.totalSupply; let S := w.reserve.collateralSupply
    let liqOut := collateralToLiquidity collAmount L S
    if collAmount > S ∨ w.obligation.depositedColl > S - collAmount then .error (.ProgramError 6008)
    else if liqOut > w.reserve.availableAmount ∨ liqOut > L ∨ liqOut > w.vaultBalance then .error (.ProgramError 6009)
    else
      let newAvail := w.reserve.availableAmount - liqOut
      let newVault := w.vaultBalance - liqOut
      if postTransferVaultCheck w.vaultBalance w.reserve.availableAmount newVault newAvail false liqOut = false
      then .error (.ProgramError 6007)
      else .ok { w with
        reserve := { w.reserve with availableAmount := newAvail, collateralSupply := S - collAmount }
        vaultBalance := newVault }

def stepRefreshReserve (w : KlendWorld) (rateDeltaBps deltaDebt fixedHostFee : Nat)
    : RuntimeResult KlendWorld :=
  if fixedHostFee > deltaDebt then .error (.ProgramError 6010)
  else
    let netVarDebt := deltaDebt - fixedHostFee
    let varProtoFee := (netVarDebt * w.reserve.protocolTakeBps) / FULL_BPS
    let absRefRate := (w.reserve.protocolTakeBps * w.reserve.referralRateBps) / FULL_BPS
    let maxRefFee := (netVarDebt * absRefRate) / FULL_BPS
    if maxRefFee > varProtoFee then .error (.ProgramError 6010)
    else .ok { w with
      reserve := { w.reserve with
        borrowedAmount    := w.reserve.borrowedAmount + deltaDebt
        protocolFees      := w.reserve.protocolFees + fixedHostFee + varProtoFee - maxRefFee
        pendingRefFees    := w.reserve.pendingRefFees + maxRefFee
        cumulativeRateBps := w.reserve.cumulativeRateBps + rateDeltaBps } }

def stepBorrow (w : KlendWorld) (borrowAmt origFee : Nat) : RuntimeResult KlendWorld :=
  if borrowAmt = 0 ∨ origFee ≥ borrowAmt then .error (.ProgramError 6001)
  else if w.reserve.emergencyMode = true ∨ w.reserve.version ≠ PROGRAM_VERSION then .error (.ProgramError 6002)
  else if w.obligation.adjDebtValue ≥ w.obligation.allowedBorrowValue then .error (.ProgramError 6011)
  else if borrowAmt > w.reserve.availableAmount ∨ borrowAmt > w.vaultBalance then .error (.ProgramError 6009)
  else
    let newAvail := w.reserve.availableAmount - borrowAmt
    let newVault := w.vaultBalance - borrowAmt
    if postTransferVaultCheck w.vaultBalance w.reserve.availableAmount newVault newAvail false borrowAmt = false
    then .error (.ProgramError 6007)
    else .ok { w with
      reserve := { w.reserve with availableAmount := newAvail, borrowedAmount := w.reserve.borrowedAmount + borrowAmt }
      obligation := { w.obligation with borrowedAmt := w.obligation.borrowedAmt + borrowAmt }
      vaultBalance := newVault }

def stepRepay (w : KlendWorld) (repayAmt settleAmt : Nat) : RuntimeResult KlendWorld :=
  if repayAmt = 0 ∨ settleAmt > repayAmt then .error (.ProgramError 6001)
  else if w.reserve.emergencyMode = true ∨ w.reserve.version ≠ PROGRAM_VERSION then .error (.ProgramError 6002)
  else if settleAmt > w.obligation.borrowedAmt ∨ settleAmt > w.reserve.borrowedAmount then .error (.ProgramError 6012)
  else if w.reserve.availableAmount + repayAmt > U64_MAX then .error (.ProgramError 6006)
  else
    let newAvail := w.reserve.availableAmount + repayAmt
    let newVault := w.vaultBalance + repayAmt
    if postTransferVaultCheck w.vaultBalance w.reserve.availableAmount newVault newAvail true repayAmt = false
    then .error (.ProgramError 6007)
    else .ok { w with
      reserve := { w.reserve with availableAmount := newAvail, borrowedAmount := w.reserve.borrowedAmount - settleAmt }
      obligation := { w.obligation with borrowedAmt := w.obligation.borrowedAmt - settleAmt }
      vaultBalance := newVault }

def stepLiquidate (w : KlendWorld) (repayAmt settleAmt withdrawColl : Nat) : RuntimeResult KlendWorld :=
  if repayAmt = 0 ∨ settleAmt > repayAmt then .error (.ProgramError 6001)
  else if w.reserve.emergencyMode = true ∨ w.reserve.version ≠ PROGRAM_VERSION then .error (.ProgramError 6002)
  else if w.obligation.adjDebtValue < w.obligation.unhealthyBorrowVal then .error (.ProgramError 6013)
  else if settleAmt > w.obligation.borrowedAmt ∨ settleAmt > w.reserve.borrowedAmount then .error (.ProgramError 6012)
  else if withdrawColl > w.obligation.depositedColl ∨ w.reserve.availableAmount + repayAmt > U64_MAX then .error (.ProgramError 6014)
  else
    let newAvail := w.reserve.availableAmount + repayAmt
    let newVault := w.vaultBalance + repayAmt
    if postTransferVaultCheck w.vaultBalance w.reserve.availableAmount newVault newAvail true repayAmt = false
    then .error (.ProgramError 6007)
    else .ok { w with
      reserve := { w.reserve with availableAmount := newAvail, borrowedAmount := w.reserve.borrowedAmount - settleAmt }
      obligation := { w.obligation with
        depositedColl := w.obligation.depositedColl - withdrawColl
        borrowedAmt   := w.obligation.borrowedAmt - settleAmt }
      vaultBalance := newVault }

def stepSocializeLoss (w : KlendWorld) (liqAmount : Nat) : RuntimeResult KlendWorld :=
  if w.obligation.depositedColl ≠ 0 ∨ w.obligation.borrowedAmt = 0 then .error (.ProgramError 6015)
  else
    let forgiveAmt := min liqAmount w.obligation.borrowedAmt
    let newBorrowed := w.reserve.borrowedAmount - forgiveAmt
    let rem0 := w.reserve.availableAmount + newBorrowed
    let newRefFees := min w.reserve.referrerFees rem0
    let rem1 := rem0 - newRefFees
    let newPendRef := min w.reserve.pendingRefFees rem1
    let newProtoFees := min w.reserve.protocolFees (rem1 - newPendRef)
    let newVersion := if forgiveAmt ≥ w.reserve.totalSupply then U64_MAX else w.reserve.version
    .ok { w with
      reserve := { w.reserve with
        version := newVersion, borrowedAmount := newBorrowed,
        referrerFees := newRefFees, pendingRefFees := newPendRef, protocolFees := newProtoFees }
      obligation := { w.obligation with borrowedAmt := w.obligation.borrowedAmt - forgiveAmt } }

/-! ### 5. Local Invariant Preservation & Global Composition -/

theorem stepDepositLiquidity_preserves_inv {w w' : KlendWorld} {amt : Nat}
    (hInv : GlobalInv w) (hOk : stepDepositLiquidity w amt = .ok w') :
    GlobalInv w' ∧ w'.reserve.totalSupply ≥ w.reserve.totalSupply := by
  unfold stepDepositLiquidity at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨⟨?_, ?_, h3, h4, h5, h6, h7, h8, ?_, h10⟩, ?_⟩ <;>
    simp [ReserveState.totalSupply, ReserveState.totalFees] at * <;> omega

theorem stepRedeemCollateral_preserves_inv {w w' : KlendWorld} {coll : Nat}
    (hInv : GlobalInv w) (hOk : stepRedeemCollateral w coll = .ok w') : GlobalInv w' := by
  unfold stepRedeemCollateral at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
  obtain ⟨hC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hL, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨?_, ?_, h3, h4, h5, h6, h7, h8, ?_, h10⟩ <;>
    simp [ReserveState.totalSupply, ReserveState.totalFees] at * <;> omega

theorem stepRefreshReserve_preserves_inv {w w' : KlendWorld} {rD dD fh : Nat}
    (hInv : GlobalInv w) (hOk : stepRefreshReserve w rD dD fh = .ok w') :
    GlobalInv w' ∧ w'.reserve.totalSupply ≥ w.reserve.totalSupply ∧
    w'.reserve.cumulativeRateBps ≥ w.reserve.cumulativeRateBps := by
  unfold stepRefreshReserve at hOk
  obtain ⟨hFh, hOk⟩ := ite_err_eq_ok hOk; dsimp only at hOk
  obtain ⟨hRef, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hVarLe : ((dD - fh) * w.reserve.protocolTakeBps) / FULL_BPS ≤ dD - fh := by
    have hmul : (dD - fh) * w.reserve.protocolTakeBps ≤ FULL_BPS * (dD - fh) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right (dD - fh) h4
    exact Nat.div_le_of_le_mul hmul
  refine ⟨⟨?_, h2, ?_, h4, h5, h6, h7, h8, h9, ?_⟩, ?_, ?_⟩ <;>
    simp [ReserveState.totalSupply, ReserveState.totalFees] at * <;> omega

theorem stepBorrow_preserves_inv {w w' : KlendWorld} {bAmt oFee : Nat}
    (hInv : GlobalInv w) (hOk : stepBorrow w bAmt oFee = .ok w') :
    GlobalInv w' ∧ w'.reserve.totalSupply = w.reserve.totalSupply := by
  unfold stepBorrow at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hAv, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨⟨?_, ?_, h3, h4, h5, h6, h7, h8, h9, ?_⟩, ?_⟩ <;>
    simp [ReserveState.totalSupply, ReserveState.totalFees] at * <;> omega

theorem stepRepay_preserves_inv {w w' : KlendWorld} {rAmt sAmt : Nat}
    (hInv : GlobalInv w) (hOk : stepRepay w rAmt sAmt = .ok w') :
    GlobalInv w' ∧ w'.reserve.totalSupply ≥ w.reserve.totalSupply := by
  unfold stepRepay at hOk
  obtain ⟨hSR, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hSB, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨⟨?_, ?_, h3, h4, h5, h6, h7, h8, h9, ?_⟩, ?_⟩ <;>
    simp [ReserveState.totalSupply, ReserveState.totalFees] at * <;> omega

theorem stepLiquidate_preserves_inv {w w' : KlendWorld} {rAmt sAmt wColl : Nat}
    (hInv : GlobalInv w) (hOk : stepLiquidate w rAmt sAmt wColl = .ok w') :
    GlobalInv w' ∧ w.obligation.adjDebtValue ≥ w.obligation.unhealthyBorrowVal := by
  unfold stepLiquidate at hOk
  obtain ⟨hSR, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hUn, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨hSB, hOk⟩ := ite_err_eq_ok hOk
  obtain ⟨hWC, hOk⟩ := ite_err_eq_ok hOk; obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk
  injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨⟨?_, ?_, h3, h4, h5, h6, h7, h8, ?_, ?_⟩, by omega⟩ <;>
    simp [ReserveState.totalFees] at * <;> omega

theorem stepSocializeLoss_preserves_inv {w w' : KlendWorld} {liqAmt : Nat}
    (hInv : GlobalInv w) (hOk : stepSocializeLoss w liqAmt = .ok w') : GlobalInv w' := by
  unfold stepSocializeLoss at hOk
  obtain ⟨_, hOk⟩ := ite_err_eq_ok hOk; injection hOk with hw'; subst hw'
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩ <;> simp [ReserveState.totalFees] at * <;> omega

inductive KlendAction where
  | depositLiquidity (a : Nat) | redeemCollateral (c : Nat) | refreshReserve (r d f : Nat)
  | borrow (b o : Nat) | repay (r s : Nat) | liquidate (r s c : Nat) | socializeLoss (a : Nat)

def klendSystem (init : KlendWorld → Prop) : SolanaSystem KlendWorld KlendAction where
  init := init
  step w act := match act with
    | .depositLiquidity a   => stepDepositLiquidity w a
    | .redeemCollateral c   => stepRedeemCollateral w c
    | .refreshReserve r d f => stepRefreshReserve w r d f
    | .borrow b o           => stepBorrow w b o
    | .repay r s            => stepRepay w r s
    | .liquidate r s c      => stepLiquidate w r s c
    | .socializeLoss a      => stepSocializeLoss w a

theorem klend_global_inductive_invariant (init : KlendWorld → Prop)
    (hInit : ∀ w, init w → GlobalInv w) :
    ∀ w, Reachable (klendSystem init) w → GlobalInv w := by
  apply inductive_invariant (klendSystem init) GlobalInv hInit
  intro w act w' hInv hStep
  cases act with
  | depositLiquidity a   => exact (stepDepositLiquidity_preserves_inv hInv hStep).1
  | redeemCollateral c   => exact stepRedeemCollateral_preserves_inv hInv hStep
  | refreshReserve r d f => exact (stepRefreshReserve_preserves_inv hInv hStep).1
  | borrow b o           => exact (stepBorrow_preserves_inv hInv hStep).1
  | repay r s            => exact (stepRepay_preserves_inv hInv hStep).1
  | liquidate r s c      => exact (stepLiquidate_preserves_inv hInv hStep).1
  | socializeLoss a      => exact stepSocializeLoss_preserves_inv hInv hStep

/-! ### 6. Concrete Counterexample: Tier-4 `PermanentDelegate` Vault Drain DoS -/

/-- **Counterexample (`utils/constraints.rs:47`, `lending_checks.rs:492-501`)**:
    `SUPPORTED_LIQUIDITY_MINT_TOKEN_EXTENSIONS` whitelists `PermanentDelegate` (`constraints.rs:47`).
    If `permanentDelegate = some d` debits even 1 lamport from `supply_vault` off-protocol
    (`vaultBalance < availableAmount`), `postTransferVaultCheck` (`lending_checks.rs:492`)
    fails (unsigned underflow in Rust with `overflow-checks = true`), permanently DoS-ing deposits! -/
theorem counterexample_permanent_delegate_vault_drain_dos :
    ∃ (w : KlendWorld) (d : Pubkey),
      checkSupportedLiquidityMint w.liqMintInfo = true ∧
      RiskTier.ofProfile (classifyMint w.liqMintInfo) = .tier4PermanentDelegate ∧
      w.liqMintInfo.extensions.permanentDelegate = some d ∧
      w.vaultBalance < w.reserve.availableAmount ∧
      ∀ amt, (stepDepositLiquidity w amt).isOk = false := by
  let d : Pubkey := 42
  let pdMint : Mint := {
    programKind := .token2022, decimals := 6, supply := 1000000, isInitialized := true,
    mintAuthority := none, freezeAuthority := none, extensions := { permanentDelegate := some d } }
  let cMint : Mint := {
    programKind := .splToken, decimals := 6, supply := 1000, isInitialized := true,
    mintAuthority := some 1, freezeAuthority := none }
  let w : KlendWorld := {
    reserve := {
      version := PROGRAM_VERSION, availableAmount := 1000, borrowedAmount := 0,
      protocolFees := 0, referrerFees := 0, pendingRefFees := 0, collateralSupply := 1000,
      cumulativeRateBps := FULL_BPS, depositLimit := 1000000,
      protocolTakeBps := 1000, referralRateBps := 2000, emergencyMode := false }
    obligation := {
      adjDebtValue := 0, allowedBorrowValue := 0, unhealthyBorrowVal := 0,
      depositedColl := 0, borrowedAmt := 0 }
    vaultBalance := 999, liqMintInfo := pdMint, collMintInfo := cMint }
  refine ⟨w, d, rfl, rfl, rfl, by decide, ?_⟩
  intro amt; unfold stepDepositLiquidity
  split; · rfl
  split; · rfl
  split; · rfl
  dsimp only
  split; · rfl
  split; · rfl
  split; · rfl
  simp only [postTransferVaultCheck, w, show (999 < 1000) by decide, true_or, ↓reduceIte]; rfl

end Solana.Protocols.KaminoLend
