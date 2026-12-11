/-
  Evm/Protocols/Resupply/Global.lean — Formal Model & Verification of Resupply (`ResupplyPair.sol`, DefiLlama #69)
  Verbatim Lean 4 translation of `protocol/pair/ResupplyPairCore.sol:273-287,567-589,636-706,732-737,838-890,911-1057`,
  `protocol/ResupplyPair.sol:414-424`, `protocol/BasicVaultOracle.sol:22-27`, and `libraries/VaultAccount.sol:16-38`.
  Defensive verification of CDP Borrow & Collateral Conservation (`compose2`, zero wrappers)
  and machine-checked counterexample for the empty ERC-4626 collateral vault rate-inflation seam.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.Resupply
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim `VaultAccount`, `BasicVaultOracle` & `_isSolvent` Math -/
@[inline] def BPS : Nat := 10000
@[inline] def EXCHANGE_PRECISION : Nat := 1000000000000000000
@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-- `VaultAccountingLibrary.toShares` (`roundUp = true`, `VaultAccount.sol:16-25`). -/
def toBorrowShares (totalAmt totalSh amt : Nat) : Nat :=
  if totalAmt == 0 then amt
  else let s := (amt * totalSh) / totalAmt; if totalSh > 0 && (s * totalAmt) / totalSh < amt then s + 1 else s

/-- `VaultAccountingLibrary.toAmount` (`roundUp = true`, `VaultAccount.sol:29-38`). -/
def toBorrowAmount (totalAmt totalSh sh : Nat) : Nat :=
  if totalSh == 0 then sh
  else let a := (sh * totalAmt) / totalSh; if totalAmt > 0 && (a * totalSh) / totalAmt < sh then a + 1 else a

/-- Underlying ERC-4626 `convertToAssets(shares)` (`BasicVaultOracle.sol:23`) & inverse exchange rate
    `1e36 / convertToAssets(1e18)` (`ResupplyPairCore.sol:575-578`, prior to the `!= 0` / `< 1e22` patch). -/
@[inline] def vaultConvertToAssets (vaultAssets vaultShares shares : Nat) : Nat :=
  if vaultShares == 0 then shares else (shares * vaultAssets) / vaultShares
@[inline] def oraclePrice (vaultAssets vaultShares : Nat) : Nat := vaultConvertToAssets vaultAssets vaultShares EXCHANGE_PRECISION
@[inline] def rawExchangeRate (vaultAssets vaultShares : Nat) : Nat :=
  let p := oraclePrice vaultAssets vaultShares; if p == 0 then 0 else (EXCHANGE_PRECISION * EXCHANGE_PRECISION) / p

/-- Verbatim `_isSolvent` LTV check (`ResupplyPairCore.sol:273-287`, scaled to `BPS = 10000`). -/
@[inline] def isSolventPos (borrowerDebt collAmt exchRate ltvBps : Nat) : Bool :=
  if ltvBps == 0 || borrowerDebt == 0 then true
  else if collAmt == 0 then false
  else (((borrowerDebt * exchRate * BPS) / EXCHANGE_PRECISION) / collAmt) ≤ ltvBps

private theorem toBorrowAmount_self (amt sh : Nat) (hSh : sh > 0) : toBorrowAmount amt sh sh = amt := by
  unfold toBorrowAmount
  have hNe : (sh == 0) = false := by cases sh with | zero => omega | succ _ => rfl
  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_div_right amt hSh]
  by_cases hAmt : amt = 0
  · subst hAmt; simp
  · have hPos : amt > 0 := Nat.pos_of_ne_zero hAmt; simp [hPos, Nat.mul_div_right sh hPos]

/-! ### 2. Multi-Account Adversarial State (`ResupplyPairCore.sol:93-112`) -/
structure ResupplyWorld where
  collateralVaultAssets : Nat           -- ERC-4626 underlying `totalAssets()` (`BasicVaultOracle.sol:23`)
  collateralVaultShares : Nat           -- ERC-4626 collateral `totalSupply()` (`BasicVaultOracle.sol:23`)
  totalBorrowAmount     : Nat           -- `totalBorrow.amount` (`ResupplyPairCore.sol:102`)
  totalBorrowShares     : Nat           -- `totalBorrow.shares` (`ResupplyPairCore.sol:102`)
  pairCollBal           : Nat           -- `totalCollateral()` actual pair balance (`ResupplyPair.sol:414`)
  totalUserColl         : Nat           -- sum of accounted `_userCollateralBalance`
  reusdMinted           : Nat           -- total `reUSD` debt minted by pair (`ResupplyPairCore.sol:671`)
  userCollateral        : Address → Nat -- `_userCollateralBalance` (`ResupplyPairCore.sol:109`)
  userBorrowShares      : Address → Nat -- `_userBorrowShares` (`ResupplyPairCore.sol:111`)
  userReusd             : Address → Nat -- multi-account external `reUSD` balances
  ltvBps                : Nat           -- `maxLTV` in bps (`ResupplyPairCore.sol:52`, ≤ 10000)
  collToken             : TokenSpec     -- collateral ERC-4626 share token spec

/-! ### 3. Raw Subsystem A: Collateral Deposit, Borrow, Repay & External Vault Donation -/
inductive BorrowAction where
  | addCollateralVault (caller : Address) (collAmt : Nat)   -- `ResupplyPairCore.sol:732-737`
  | borrow             (caller : Address) (borrowAmt : Nat) -- `ResupplyPairCore.sol:636-706`
  | repay              (borrower : Address) (shares : Nat)  -- `ResupplyPairCore.sol:838-890`
  | donateToVault      (underlyingAmt : Nat)                -- permissionless ERC-4626 donation

def stepBorrow (s : ResupplyWorld) (act : BorrowAction) : RuntimeResult ResupplyWorld :=
  match act with
  | .addCollateralVault caller collAmt =>
    if collAmt == 0 then .error (.Revert "ZeroCollateral")
    else let deliv := deliveredAmount s.collToken collAmt; .ok { s with
      pairCollBal := s.pairCollBal + deliv, totalUserColl := s.totalUserColl + collAmt,
      userCollateral := updAddr s.userCollateral caller (s.userCollateral caller + collAmt) }
  | .borrow caller borrowAmt =>
    if borrowAmt == 0 then .error (.Revert "InsufficientBorrowAmount")
    else
      let sharesAdded := toBorrowShares s.totalBorrowAmount s.totalBorrowShares borrowAmt
      let newTotalAmt := s.totalBorrowAmount + borrowAmt; let newTotalSh := s.totalBorrowShares + sharesAdded
      let newUserSh := s.userBorrowShares caller + sharesAdded
      let newUserDebt := toBorrowAmount newTotalAmt newTotalSh newUserSh
      let exchRate := rawExchangeRate s.collateralVaultAssets s.collateralVaultShares
      if !isSolventPos newUserDebt (s.userCollateral caller) exchRate s.ltvBps then .error (.Revert "Insolvent")
      else .ok { s with
        totalBorrowAmount := newTotalAmt, totalBorrowShares := newTotalSh, reusdMinted := s.reusdMinted + borrowAmt,
        userBorrowShares := updAddr s.userBorrowShares caller newUserSh,
        userReusd := updAddr s.userReusd caller (s.userReusd caller + borrowAmt) }
  | .repay borrower shares =>
    if shares == 0 then .error (.Revert "ZeroShares")
    else if shares > s.userBorrowShares borrower || shares > s.totalBorrowShares then .error .InsufficientBalance
    else let amtRepaid := min s.totalBorrowAmount (toBorrowAmount s.totalBorrowAmount s.totalBorrowShares shares); .ok { s with
      totalBorrowAmount := s.totalBorrowAmount - amtRepaid, totalBorrowShares := s.totalBorrowShares - shares,
      reusdMinted := s.reusdMinted - amtRepaid,
      userBorrowShares := updAddr s.userBorrowShares borrower (s.userBorrowShares borrower - shares) }
  | .donateToVault underlyingAmt =>
    if underlyingAmt == 0 then .error (.Revert "ZeroDonation")
    else .ok { s with collateralVaultAssets := s.collateralVaultAssets + underlyingAmt }

/-! ### 4. Raw Subsystem B: Liquidation & Collateral Redemption (`ResupplyPairCore.sol:911-1057`) -/
inductive LiquidateAction where
  | liquidate        (borrower : Address) -- `ResupplyPairCore.sol:994-1057`
  | redeemCollateral (debtAmt : Nat)      -- `ResupplyPairCore.sol:911-973`

def stepLiquidate (s : ResupplyWorld) (act : LiquidateAction) : RuntimeResult ResupplyWorld :=
  match act with
  | .liquidate borrower =>
    let bShares := s.userBorrowShares borrower
    if bShares == 0 || bShares > s.totalBorrowShares || s.userCollateral borrower > s.totalUserColl then
      .error (.Revert "InvalidBorrowerState")
    else
      let exchRate := rawExchangeRate s.collateralVaultAssets s.collateralVaultShares
      let bDebt := toBorrowAmount s.totalBorrowAmount s.totalBorrowShares bShares
      if isSolventPos bDebt (s.userCollateral borrower) exchRate s.ltvBps then .error (.Revert "BorrowerSolvent")
      else
        let amtRepaid := min s.totalBorrowAmount bDebt
        let collSeized := min (s.userCollateral borrower) ((bDebt * exchRate) / EXCHANGE_PRECISION)
        .ok { s with
          totalBorrowAmount := s.totalBorrowAmount - amtRepaid, totalBorrowShares := s.totalBorrowShares - bShares,
          reusdMinted := s.reusdMinted - amtRepaid, pairCollBal := s.pairCollBal - collSeized,
          totalUserColl := s.totalUserColl - collSeized, userBorrowShares := updAddr s.userBorrowShares borrower 0,
          userCollateral := updAddr s.userCollateral borrower (s.userCollateral borrower - collSeized) }
  | .redeemCollateral debtAmt =>
    if debtAmt == 0 || debtAmt > s.totalBorrowAmount then .error (.Revert "InsufficientDebtToRedeem")
    else
      let collFreed := (debtAmt * rawExchangeRate s.collateralVaultAssets s.collateralVaultShares) / EXCHANGE_PRECISION
      if collFreed > s.totalUserColl || collFreed > s.pairCollBal then .error (.Revert "InsufficientCollateral")
      else .ok { s with
        totalBorrowAmount := s.totalBorrowAmount - debtAmt, reusdMinted := s.reusdMinted - debtAmt,
        pairCollBal := s.pairCollBal - collFreed, totalUserColl := s.totalUserColl - collFreed }

/-! ### 5. CDP Borrow & Collateral Conservation (`compose2_inductive_invariant`) -/
def GlobalInv (s : ResupplyWorld) : Prop :=
  isSafeErc20 s.collToken ∧ s.ltvBps ≤ BPS ∧
  s.pairCollBal ≥ s.totalUserColl ∧ s.reusdMinted ≤ s.totalBorrowAmount ∧
  (s.totalBorrowShares = 0 → s.totalBorrowAmount = 0)

private theorem stepBorrow_preserves (s : ResupplyWorld) (a : BorrowAction) (s' : ResupplyWorld)
    (hInv : GlobalInv s) (hStep : stepBorrow s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hLtv, hColl, hDebt, hZero⟩
  cases a with
  | addCollateralVault _ collAmt =>
    simp only [stepBorrow] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; refine ⟨hSafe, hLtv, ?_, hDebt, hZero⟩
    dsimp only; rw [safeErc20_exact_delivery s.collToken collAmt hSafe]; omega
  | borrow _ borrowAmt =>
    simp only [stepBorrow] at hStep; split at hStep; · contradiction
    rename_i hAmtNe; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; refine ⟨hSafe, hLtv, hColl, by dsimp only; omega, ?_⟩
    dsimp only; intro hShZero
    have hAddedZero : toBorrowShares s.totalBorrowAmount s.totalBorrowShares borrowAmt = 0 := by omega
    have hAmtZero : s.totalBorrowAmount = 0 := hZero (by omega)
    simp [toBorrowShares, hAmtZero] at hAddedZero; subst hAddedZero; simp at hAmtNe
  | repay _ shares =>
    simp only [stepBorrow] at hStep; split at hStep; · contradiction
    rename_i hShNe; split at hStep; · contradiction
    rename_i hBounds; injection hStep with hEq; subst hEq
    refine ⟨hSafe, hLtv, hColl, by dsimp only; omega, ?_⟩
    dsimp only; intro hSubZero
    have hPos : shares > 0 := by cases shares with | zero => simp at hShNe | succ _ => omega
    have hLe : shares ≤ s.totalBorrowShares := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBounds; omega
    have hEqSh : shares = s.totalBorrowShares := by omega
    rw [hEqSh, toBorrowAmount_self s.totalBorrowAmount s.totalBorrowShares (by omega)]; omega
  | donateToVault _ =>
    simp only [stepBorrow] at hStep; split at hStep; · contradiction
    injection hStep with hEq; subst hEq; exact ⟨hSafe, hLtv, hColl, hDebt, hZero⟩

private theorem stepLiquidate_preserves (s : ResupplyWorld) (a : LiquidateAction) (s' : ResupplyWorld)
    (hInv : GlobalInv s) (hStep : stepLiquidate s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSafe, hLtv, hColl, hDebt, hZero⟩
  cases a with
  | liquidate borrower =>
    simp only [stepLiquidate] at hStep; split at hStep; · contradiction
    rename_i hValid; split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hValid
    refine ⟨hSafe, hLtv, by dsimp only; omega, by dsimp only; omega, ?_⟩
    dsimp only; intro hSubZero
    have hEqSh : s.userBorrowShares borrower = s.totalBorrowShares := by omega
    rw [hEqSh, toBorrowAmount_self s.totalBorrowAmount s.totalBorrowShares (by omega)]; omega
  | redeemCollateral _ =>
    simp only [stepLiquidate] at hStep; split at hStep; · contradiction
    split at hStep; · contradiction
    injection hStep with hEq; subst hEq
    exact ⟨hSafe, hLtv, by dsimp only; omega, by dsimp only; omega,
      fun h => by dsimp only; have := hZero h; omega⟩

/-- **Theorem 1 (Resupply CDP Borrow & Collateral Conservation — Wrapper-Free `compose2`)**. -/
theorem resupply_solvency_inductive
    (init : ResupplyWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepBorrow stepLiquidate) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepBorrow stepLiquidate hInit
    stepBorrow_preserves stepLiquidate_preserves

/-! ### 6. Counterexample Seam: Empty ERC-4626 Vault Donation Rate Inflation -/
/-- **Theorem 2 (Counterexample Seam — Empty ERC-4626 Vault Rate Inflation)**:
    Depositing 1 wei collateral share + donating `2e18` underlying inflates `convertToAssets(1e18) > 1e36`,
    collapsing `rawExchangeRate = 0` (`ResupplyPairCore.sol:578`) so `_isSolvent` passes (`ResupplyPairCore.sol:285`)
    for `10_000_000e18` unbacked `reUSD` (`userReusd > collateralVaultAssets`) while `GlobalInv` holds. -/
theorem counterexample_resupply_empty_vault_rate_inflation_seam :
    ∃ (s₀ s1 s2 s3 : ResupplyWorld) (attacker : Address),
      GlobalInv s₀ ∧ GlobalInv s3 ∧
      stepBorrow s₀ (.addCollateralVault attacker 1) = .ok s1 ∧
      stepBorrow s1 (.donateToVault (2 * EXCHANGE_PRECISION)) = .ok s2 ∧
      rawExchangeRate s2.collateralVaultAssets s2.collateralVaultShares = 0 ∧
      stepBorrow s2 (.borrow attacker (10000000 * EXCHANGE_PRECISION)) = .ok s3 ∧
      Reachable (compose2 (· = s₀) stepBorrow stepLiquidate) s3 ∧
      s3.userCollateral attacker = 1 ∧ s3.userReusd attacker = 10000000 * EXCHANGE_PRECISION ∧
      s3.userReusd attacker > s3.collateralVaultAssets := by
  let attacker := addr 1
  let s₀ : ResupplyWorld := {
    collateralVaultAssets := 1, collateralVaultShares := 1, totalBorrowAmount := 0, totalBorrowShares := 0,
    pairCollBal := 0, totalUserColl := 0, reusdMinted := 0,
    userCollateral := fun _ => 0, userBorrowShares := fun _ => 0, userReusd := fun _ => 0,
    ltvBps := 9500, collToken := specWeth }
  let s1 : ResupplyWorld := { s₀ with
    pairCollBal := 1, totalUserColl := 1, userCollateral := updAddr s₀.userCollateral attacker 1 }
  let s2 : ResupplyWorld := { s1 with collateralVaultAssets := 1 + 2 * EXCHANGE_PRECISION }
  let s3 : ResupplyWorld := { s2 with
    totalBorrowAmount := 10000000 * EXCHANGE_PRECISION, totalBorrowShares := 10000000 * EXCHANGE_PRECISION,
    reusdMinted := 10000000 * EXCHANGE_PRECISION,
    userBorrowShares := updAddr s2.userBorrowShares attacker (10000000 * EXCHANGE_PRECISION),
    userReusd := updAddr s2.userReusd attacker (10000000 * EXCHANGE_PRECISION) }
  have hPosE : EXCHANGE_PRECISION > 0 := by unfold EXCHANGE_PRECISION; omega
  have hInv0 : GlobalInv s₀ := ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [s₀, BPS], by simp [s₀], by simp [s₀], fun _ => rfl⟩
  have h1 : stepBorrow s₀ (.addCollateralVault attacker 1) = .ok s1 := by simp [stepBorrow, s₀, s1, deliveredAmount, specWeth]
  have h2 : stepBorrow s1 (.donateToVault (2 * EXCHANGE_PRECISION)) = .ok s2 := by
    have hNe : (2 * EXCHANGE_PRECISION == 0) = false := beq_false_of_ne (by omega)
    simp [stepBorrow, s1, s2, s₀, hNe]
  have hRate0 : rawExchangeRate s2.collateralVaultAssets s2.collateralVaultShares = 0 := by
    dsimp only [rawExchangeRate, oraclePrice, vaultConvertToAssets, s2, s1, s₀]
    simp only [Nat.div_one, beq_iff_eq, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
    split; · rfl
    · exact Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) hPosE)
  have h3 : stepBorrow s2 (.borrow attacker (10000000 * EXCHANGE_PRECISION)) = .ok s3 := by
    have hNe : (10000000 * EXCHANGE_PRECISION == 0) = false := beq_false_of_ne (by omega)
    have hRateEq : rawExchangeRate (1 + 2 * EXCHANGE_PRECISION) 1 = 0 := hRate0
    simp only [stepBorrow, hNe, s2, s3, s1, s₀, hRateEq, toBorrowShares, toBorrowAmount,
               isSolventPos, BPS, updAddr, Nat.zero_add, Nat.mul_zero, Nat.zero_mul, Nat.zero_div, beq_self_eq_true, ↓reduceIte]
    simp
  have hR3 : Reachable (compose2 (· = s₀) stepBorrow stepLiquidate) s3 :=
    .step (.step (.step (.init rfl) (a := Action2.a (.addCollateralVault attacker 1)) h1)
      (a := Action2.a (.donateToVault (2 * EXCHANGE_PRECISION))) h2) (a := Action2.a (.borrow attacker (10000000 * EXCHANGE_PRECISION))) h3
  exact ⟨s₀, s1, s2, s3, attacker, hInv0, resupply_solvency_inductive (· = s₀) (fun _ h => h ▸ hInv0) s3 hR3,
    h1, h2, hRate0, h3, hR3, by simp [s3, s2, s1, updAddr], by simp [s3, updAddr],
    by simp only [s3, s2, updAddr, beq_self_eq_true, ↓reduceIte]; omega⟩

end Evm.Protocols.Resupply
