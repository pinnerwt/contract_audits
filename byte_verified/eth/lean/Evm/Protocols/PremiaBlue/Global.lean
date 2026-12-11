/-
  Evm/Protocols/PremiaBlue/Global.lean — Formal Verification of Premia Blue V3 (#137)
  Audited Solidity (`/home/pgi/trading/audits/evm-next145/premia/contracts/`):
    - `pool/PoolBase.sol` (`:17-41`), `pool/PoolStorage.sol` (`:26-71, 241-271`)
    - `pool/PoolCore.sol` (`:193-326`), `pool/PoolInternal.sol` (`:627-661, 1032-1050, 1132-1241`)
    - `vault/Vault.sol` (`:13-48`), `vault/strategies/underwriter/UnderwriterVault.sol` (`:79-86, 229-235, 317-537, 741-904`)
  Composes raw subsystems (`stepPool` + `stepVault`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.PremiaBlue
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-- Multi-account adversarial global state of Premia Blue V3 (`PoolCore` + `UnderwriterVault`). -/
structure PremiaBlueWorld where
  poolEscrow         : Nat           -- Collateral balance in `Pool` (`PoolStorage.sol:168`)
  vaultShort         : Nat           -- `SHORT` (id=0) held by `UnderwriterVault` (`:785`)
  externalShort      : Nat           -- Aggregate non-vault `SHORT` (id=0) supply
  totalLong          : Nat           -- Total `LONG` (id=1) ERC-1155 supply (`PoolStorage.sol:29`)
  userShortBal       : Address → Nat -- Per-account non-vault `SHORT` balances
  userLongBal        : Address → Nat -- Per-account `LONG` balances
  unitCollat         : Nat           -- Collateral per contract (`1` Call, `strike` Put; `PoolInternal.sol:638`)
  payoffPerUnit      : Nat           -- Cached settlement intrinsic payoff per unit (`:1132-1155`)
  expired            : Bool          -- `block.timestamp >= l.maturity` (`PoolInternal.sol:1934-1942`)
  vaultCash          : Nat           -- Liquid collateral held by `UnderwriterVault`
  vaultTotalAssets   : Nat           -- `UnderwriterVaultStorage.Layout.totalAssets` (`:40`)
  vaultLockedAssets  : Nat           -- `UnderwriterVaultStorage.Layout.totalLockedAssets` (`:42`)
  vaultTotalShares   : Nat           -- ERC-4626 `_totalSupply()` (`UnderwriterVault.sol:223`)
  vaultShares        : Address → Nat -- ERC-4626 `_balanceOf(user)` (`UnderwriterVault.sol:219`)
  vaultRegistryOwner : Address       -- `IOwnable(VAULT_REGISTRY).owner()` (`UnderwriterVault.sol:970`)
  sellEnabled        : Bool          -- `UnderwriterVaultStorage.Layout.enableSell` (`:103`)
  userBal            : Address → Nat -- Multi-account external ERC-20 balances
  token              : TokenSpec     -- Collateral ERC-20 token specification

@[inline] def totalShort (s : PremiaBlueWorld) : Nat := s.vaultShort + s.externalShort

inductive PoolAction where
  | writeFrom  (caller longReceiver : Address) (size : Nat) -- `PoolCore.sol:193`, `PoolInternal.sol:627`
  | annihilate (caller : Address) (size : Nat)              -- `PoolCore.sol:203`, `PoolInternal.sol:1032`
  | expire     (payoff : Nat)                               -- `PoolCore.sol:320`, `PoolInternal.sol:1132`
  | exercise   (caller : Address)                           -- `PoolCore.sol:213`, `PoolInternal.sol:1191`
  | settle     (caller : Address)                           -- `PoolCore.sol:244`, `PoolInternal.sol:1224`
  deriving DecidableEq, Repr

inductive VaultAction where
  | deposit           (caller : Address) (assets : Nat)      -- `UnderwriterVault.sol:317, 455`
  | withdraw          (caller : Address) (assets : Nat)      -- `UnderwriterVault.sol:430, 470`
  | underwrite        (buyer : Address) (size premium : Nat) -- `UnderwriterVault.sol:741, 491`
  | settleVault                                              -- `UnderwriterVault.sol:850-904`
  | updateSellEnabled (caller : Address) (flag : Bool)       -- `UnderwriterVault.sol:79, 969`
  deriving DecidableEq, Repr

/-- Raw option pool subsystem (`PoolCore.sol` + `PoolInternal.sol`): no balance-delta check on `writeFrom`. -/
def stepPool (s : PremiaBlueWorld) (act : PoolAction) : RuntimeResult PremiaBlueWorld :=
  match act with
  | .writeFrom caller longReceiver size =>
      if s.expired then .error (.Revert "Pool__OptionExpired")
      else if size == 0 then .error (.Revert "Pool__ZeroSize")
      else if s.userBal caller < size * s.unitCollat then .error .InsufficientBalance
      else .ok { s with poolEscrow := s.poolEscrow + deliveredAmount s.token (size * s.unitCollat), externalShort := s.externalShort + size, totalLong := s.totalLong + size, userShortBal := updAddr s.userShortBal caller (s.userShortBal caller + size), userLongBal := updAddr s.userLongBal longReceiver (s.userLongBal longReceiver + size), userBal := updAddr s.userBal caller (s.userBal caller - size * s.unitCollat) }
  | .annihilate caller size =>
      if size == 0 then .error (.Revert "Pool__ZeroSize")
      else if s.userShortBal caller < size || s.userLongBal caller < size || s.externalShort < size || s.totalLong < size then .error .InsufficientBalance
      else if s.poolEscrow < size * s.unitCollat then .error (.Revert "Pool__InsufficientFunds")
      else .ok { s with poolEscrow := s.poolEscrow - size * s.unitCollat, externalShort := s.externalShort - size, totalLong := s.totalLong - size, userShortBal := updAddr s.userShortBal caller (s.userShortBal caller - size), userLongBal := updAddr s.userLongBal caller (s.userLongBal caller - size), userBal := updAddr s.userBal caller (s.userBal caller + deliveredAmount s.token (size * s.unitCollat)) }
  | .expire payoff =>
      if s.expired then .error (.Revert "Pool__SettlementPriceAlreadyCached")
      else if payoff > s.unitCollat then .error (.Revert "Invalid payoff")
      else .ok { s with expired := true, payoffPerUnit := payoff }
  | .exercise caller =>
      if !s.expired then .error (.Revert "Pool__OptionNotExpired")
      else let sz := s.userLongBal caller
        if sz == 0 then .ok s else if s.totalLong < sz then .error .InsufficientBalance
        else if s.poolEscrow < sz * s.payoffPerUnit then .error (.Revert "Pool__InsufficientFunds")
        else .ok { s with poolEscrow := s.poolEscrow - sz * s.payoffPerUnit, totalLong := s.totalLong - sz, userLongBal := updAddr s.userLongBal caller 0, userBal := updAddr s.userBal caller (s.userBal caller + deliveredAmount s.token (sz * s.payoffPerUnit)) }
  | .settle caller =>
      if !s.expired then .error (.Revert "Pool__OptionNotExpired")
      else let sz := s.userShortBal caller
        if sz == 0 then .ok s else if s.externalShort < sz then .error .InsufficientBalance
        else if s.poolEscrow < sz * (s.unitCollat - s.payoffPerUnit) then .error (.Revert "Pool__InsufficientFunds")
        else .ok { s with poolEscrow := s.poolEscrow - sz * (s.unitCollat - s.payoffPerUnit), externalShort := s.externalShort - sz, userShortBal := updAddr s.userShortBal caller 0, userBal := updAddr s.userBal caller (s.userBal caller + deliveredAmount s.token (sz * (s.unitCollat - s.payoffPerUnit))) }

/-- Raw `UnderwriterVault.sol` ERC-4626 & underwriting subsystem (`:79-86, 317-537, 741-904`). -/
def stepVault (s : PremiaBlueWorld) (act : VaultAction) : RuntimeResult PremiaBlueWorld :=
  match act with
  | .deposit caller assets =>
      if assets == 0 then .error (.Revert "Vault__ZeroAsset")
      else if s.userBal caller < assets then .error .InsufficientBalance
      else let shares := if s.vaultTotalShares == 0 || s.vaultTotalAssets == 0 then assets else assets * s.vaultTotalShares / s.vaultTotalAssets
        if shares == 0 then .error (.Revert "Vault__ZeroShares")
        else .ok { s with vaultCash := s.vaultCash + deliveredAmount s.token assets, vaultTotalAssets := s.vaultTotalAssets + assets, vaultTotalShares := s.vaultTotalShares + shares, vaultShares := updAddr s.vaultShares caller (s.vaultShares caller + shares), userBal := updAddr s.userBal caller (s.userBal caller - assets) }
  | .withdraw caller assets =>
      if assets == 0 then .error (.Revert "Vault__ZeroAsset")
      else if s.vaultTotalShares == 0 then .error (.Revert "Vault__ZeroShares")
      else if s.vaultTotalAssets < s.vaultLockedAssets then .error (.Revert "Vault__InsufficientFunds")
      else if assets > s.vaultTotalAssets - s.vaultLockedAssets then .error (.Revert "Vault__MaximumAmountExceeded")
      else if s.vaultCash < assets then .error .InsufficientBalance
      else let shares := if s.vaultTotalAssets == 0 then 0 else assets * s.vaultTotalShares / s.vaultTotalAssets
        if shares == 0 then .error (.Revert "Vault__ZeroShares")
        else if s.vaultShares caller < shares then .error (.Revert "Vault__MaximumAmountExceeded")
        else .ok { s with vaultCash := s.vaultCash - assets, vaultTotalAssets := s.vaultTotalAssets - assets, vaultTotalShares := s.vaultTotalShares - shares, vaultShares := updAddr s.vaultShares caller (s.vaultShares caller - shares), userBal := updAddr s.userBal caller (s.userBal caller + deliveredAmount s.token assets) }
  | .underwrite buyer size premium =>
      if s.expired then .error (.Revert "Vault__OptionExpired")
      else if size == 0 then .error (.Revert "Vault__ZeroSize")
      else if s.vaultTotalAssets < s.vaultLockedAssets then .error (.Revert "Vault__InsufficientFunds")
      else if size * s.unitCollat >= s.vaultTotalAssets - s.vaultLockedAssets then .error (.Revert "Vault__InsufficientFunds")
      else if s.userBal buyer < premium then .error .InsufficientBalance
      else if s.vaultCash + deliveredAmount s.token premium < size * s.unitCollat then .error .InsufficientBalance
      else .ok { s with vaultCash := s.vaultCash + deliveredAmount s.token premium - size * s.unitCollat, vaultTotalAssets := s.vaultTotalAssets + premium, vaultLockedAssets := s.vaultLockedAssets + size * s.unitCollat, poolEscrow := s.poolEscrow + deliveredAmount s.token (size * s.unitCollat), vaultShort := s.vaultShort + size, totalLong := s.totalLong + size, userLongBal := updAddr s.userLongBal buyer (s.userLongBal buyer + size), userBal := updAddr s.userBal buyer (s.userBal buyer - premium) }
  | .settleVault =>
      if !s.expired then .error (.Revert "Pool__OptionNotExpired")
      else if s.vaultShort == 0 then .ok s
      else let unlocked := s.vaultShort * s.unitCollat; let collatVal := s.vaultShort * (s.unitCollat - s.payoffPerUnit)
        if s.poolEscrow < collatVal then .error (.Revert "Pool__InsufficientFunds")
        else if s.vaultLockedAssets < unlocked || s.vaultTotalAssets < unlocked - collatVal then .error (.Revert "Vault__InsufficientFunds")
        else .ok { s with poolEscrow := s.poolEscrow - collatVal, vaultShort := 0, vaultLockedAssets := s.vaultLockedAssets - unlocked, vaultCash := s.vaultCash + deliveredAmount s.token collatVal, vaultTotalAssets := s.vaultTotalAssets - (unlocked - collatVal) }
  | .updateSellEnabled caller flag =>
      if caller != s.vaultRegistryOwner then .error (.Revert "Vault__NotAuthorized")
      else .ok { s with sellEnabled := flag }

/-- Global invariant: full option collateralization & settlement solvency across `PoolCore` + `UnderwriterVault`. -/
def GlobalInv (s : PremiaBlueWorld) : Prop :=
  s.unitCollat > 0 ∧ s.payoffPerUnit ≤ s.unitCollat ∧
  (s.expired = false → totalShort s = s.totalLong) ∧ s.vaultShort * s.unitCollat = s.vaultLockedAssets ∧
  (isSafeErc20 s.token → s.poolEscrow ≥ s.totalLong * s.payoffPerUnit + totalShort s * (s.unitCollat - s.payoffPerUnit) ∧
    s.vaultCash + s.vaultLockedAssets = s.vaultTotalAssets)

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h
private theorem mul_split (n p u : Nat) (h : p ≤ u) : n * p + n * (u - p) = n * u := by rw [← Nat.mul_add, Nat.add_sub_of_le h]

theorem stepPool_preserves_inv (s : PremiaBlueWorld) (act : PoolAction) (s' : PremiaBlueWorld)
    (hInv : GlobalInv s) (hStep : stepPool s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hU, hP, hPre, hL, hS⟩
  cases act with
  | writeFrom caller longReceiver size =>
    simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    refine ⟨hU, hP, fun hE => by have := hPre hE; simp [totalShort] at this ⊢; omega, hL, fun hs => ?_⟩
    rcases hS hs with ⟨hEsc, hV⟩; have hD := safeErc20_exact_delivery s.token (size * s.unitCollat) hs
    have hSp := mul_split size s.payoffPerUnit s.unitCollat hP; exact ⟨by simp only [totalShort, hD, Nat.add_mul] at hEsc ⊢; omega, hV⟩
  | annihilate caller size =>
    simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hB, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    have hExt : size ≤ s.externalShort := by simp at hB; omega
    have hLng : size ≤ s.totalLong := by simp at hB; omega
    refine ⟨hU, hP, fun hE => by have := hPre hE; simp [totalShort] at this ⊢; omega, hL, fun hs => ?_⟩
    rcases hS hs with ⟨hEsc, hV⟩; have hSp := mul_split size s.payoffPerUnit s.unitCollat hP
    have h1 : (s.totalLong - size) * s.payoffPerUnit + size * s.payoffPerUnit = s.totalLong * s.payoffPerUnit := by rw [← Nat.add_mul, Nat.sub_add_cancel hLng]
    have h2 : (s.vaultShort + (s.externalShort - size)) * (s.unitCollat - s.payoffPerUnit) + size * (s.unitCollat - s.payoffPerUnit) = (s.vaultShort + s.externalShort) * (s.unitCollat - s.payoffPerUnit) := by rw [← Nat.add_mul]; congr 1; omega
    exact ⟨by simp only [totalShort] at hEsc ⊢; omega, hV⟩
  | expire payoff =>
    simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨hNE, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hLe, hStep⟩
    injection hStep with hEq; subst hEq; have hEF : s.expired = false := by cases h : s.expired <;> simp_all
    have hEqSL := hPre hEF; have hLe' : payoff ≤ s.unitCollat := by omega
    refine ⟨hU, hLe', by simp, hL, fun hs => ?_⟩; rcases hS hs with ⟨hEsc, hV⟩
    have hOld := mul_split s.totalLong s.payoffPerUnit s.unitCollat hP; have hNew := mul_split s.totalLong payoff s.unitCollat hLe'
    refine ⟨?_, hV⟩; dsimp only [totalShort] at hEsc hEqSL ⊢; rw [hEqSL] at hEsc ⊢; omega
  | exercise caller =>
    simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨hExp, hStep⟩
    by_cases hZ : s.userLongBal caller == 0
    · simp [hZ] at hStep; subst hStep; exact ⟨hU, hP, hPre, hL, hS⟩
    · simp only [hZ] at hStep; rcases ite_err_eq_ok hStep with ⟨hTL, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hTL' : s.userLongBal caller ≤ s.totalLong := by omega
      refine ⟨hU, hP, fun hF => by simp_all, hL, fun hs => ?_⟩; rcases hS hs with ⟨hEsc, hV⟩
      have h1 : (s.totalLong - s.userLongBal caller) * s.payoffPerUnit + s.userLongBal caller * s.payoffPerUnit = s.totalLong * s.payoffPerUnit := by rw [← Nat.add_mul, Nat.sub_add_cancel hTL']
      exact ⟨by simp only [totalShort] at hEsc ⊢; omega, hV⟩
  | settle caller =>
    simp only [stepPool] at hStep; rcases ite_err_eq_ok hStep with ⟨hExp, hStep⟩
    by_cases hZ : s.userShortBal caller == 0
    · simp [hZ] at hStep; subst hStep; exact ⟨hU, hP, hPre, hL, hS⟩
    · simp only [hZ] at hStep; rcases ite_err_eq_ok hStep with ⟨hES, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hES' : s.userShortBal caller ≤ s.externalShort := by omega
      refine ⟨hU, hP, fun hF => by simp_all, hL, fun hs => ?_⟩; rcases hS hs with ⟨hEsc, hV⟩
      have h1 : (s.vaultShort + (s.externalShort - s.userShortBal caller)) * (s.unitCollat - s.payoffPerUnit) + s.userShortBal caller * (s.unitCollat - s.payoffPerUnit) = (s.vaultShort + s.externalShort) * (s.unitCollat - s.payoffPerUnit) := by rw [← Nat.add_mul]; congr 1; omega
      exact ⟨by simp only [totalShort] at hEsc ⊢; omega, hV⟩

theorem stepVault_preserves_inv (s : PremiaBlueWorld) (act : VaultAction) (s' : PremiaBlueWorld)
    (hInv : GlobalInv s) (hStep : stepVault s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hU, hP, hPre, hL, hS⟩
  cases act with
  | deposit caller assets =>
    simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; refine ⟨hU, hP, hPre, hL, fun hs => ?_⟩
    rcases hS hs with ⟨hEsc, hV⟩; have hD := safeErc20_exact_delivery s.token assets hs; exact ⟨hEsc, by dsimp only; omega⟩
  | withdraw caller assets =>
    simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨hC, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq
    refine ⟨hU, hP, hPre, hL, fun hs => ?_⟩; rcases hS hs with ⟨hEsc, hV⟩; exact ⟨hEsc, by dsimp only; omega⟩
  | underwrite buyer size premium =>
    simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
    rcases ite_err_eq_ok hStep with ⟨hC, hStep⟩; injection hStep with hEq; subst hEq
    refine ⟨hU, hP, fun hE => by have := hPre hE; simp [totalShort] at this ⊢; omega, by dsimp only; rw [Nat.add_mul, hL], fun hs => ?_⟩
    rcases hS hs with ⟨hEsc, hV⟩; have hDP := safeErc20_exact_delivery s.token premium hs
    have hDC := safeErc20_exact_delivery s.token (size * s.unitCollat) hs; have hSp := mul_split size s.payoffPerUnit s.unitCollat hP
    exact ⟨by simp only [totalShort, hDC, Nat.add_mul] at hEsc ⊢; omega, by dsimp only; rw [hDP] at hC ⊢; omega⟩
  | settleVault =>
    simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨hExp, hStep⟩
    by_cases hZ : s.vaultShort == 0
    · simp [hZ] at hStep; subst hStep; exact ⟨hU, hP, hPre, hL, hS⟩
    · simp only [hZ] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq; have hCL : s.vaultShort * (s.unitCollat - s.payoffPerUnit) ≤ s.vaultShort * s.unitCollat := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      refine ⟨hU, hP, fun hF => by simp_all, by dsimp only; omega, fun hs => ?_⟩; rcases hS hs with ⟨hEsc, hV⟩
      have hD := safeErc20_exact_delivery s.token (s.vaultShort * (s.unitCollat - s.payoffPerUnit)) hs
      exact ⟨by simp only [totalShort, Nat.add_mul] at hEsc ⊢; omega, by dsimp only; rw [hD]; omega⟩
  | updateSellEnabled caller flag =>
    simp only [stepVault] at hStep; rcases ite_err_eq_ok hStep with ⟨_, hStep⟩; injection hStep with hEq; subst hEq; exact ⟨hU, hP, hPre, hL, hS⟩

/-- **Theorem 1 (Premia Blue V3 Full-Collateralization & Vault Solvency — Wrapper-Free `compose2`)**. -/
theorem premia_blue_solvency_inductive (init : PremiaBlueWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepPool stepVault) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepPool stepVault hInit stepPool_preserves_inv stepVault_preserves_inv

def specFot100Bps : TokenSpec := { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }
def mkPremiaInit (tok : TokenSpec) (lp buyer owner : Address) : PremiaBlueWorld :=
  { poolEscrow := 0, vaultShort := 0, externalShort := 0, totalLong := 0, userShortBal := fun _ => 0, userLongBal := fun _ => 0,
    unitCollat := 100, payoffPerUnit := 0, expired := false, vaultCash := 0, vaultTotalAssets := 0, vaultLockedAssets := 0,
    vaultTotalShares := 0, vaultShares := fun _ => 0, vaultRegistryOwner := owner, sellEnabled := false,
    userBal := fun a => if a == lp then 1000 else if a == buyer then 1000 else 0, token := tok }

/-- **Theorem 2 (Counterexample — Vault Lockup DoS, ITM Underwriting Loss & FoT Collateral Shortfall)**. -/
theorem counterexample_premia_lockup_itm_loss_and_fot_seam :
    ∃ (lp buyer owner : Address) (s1 s2 s3 s4 s5 s6 sFot1 : PremiaBlueWorld),
      let s0 := mkPremiaInit specWeth lp buyer owner; let sFot0 := mkPremiaInit specFot100Bps lp buyer owner
      GlobalInv s0 ∧ stepVault s0 (.deposit lp 1000) = .ok s1 ∧ stepVault s1 (.underwrite buyer 8 50) = .ok s2 ∧
      stepVault s2 (.withdraw lp 500) = .error (.Revert "Vault__MaximumAmountExceeded") ∧
      stepPool s2 (.expire 60) = .ok s3 ∧ stepPool s3 (.exercise buyer) = .ok s4 ∧ stepVault s4 .settleVault = .ok s5 ∧
      s5.poolEscrow = 0 ∧ s5.vaultTotalAssets = 570 ∧ s5.vaultLockedAssets = 0 ∧
      stepVault s5 (.withdraw lp 500) = .ok s6 ∧ ¬ isSafeErc20 sFot0.token ∧
      stepPool sFot0 (.writeFrom lp lp 10) = .ok sFot1 ∧ sFot1.poolEscrow = 990 ∧
      sFot1.totalLong * sFot1.unitCollat = 1000 ∧ stepPool sFot1 (.annihilate lp 10) = .error (.Revert "Pool__InsufficientFunds") := by
  let lp := addr 0x1111; let buyer := addr 0x2222; let owner := addr 0x3333
  let s0 := mkPremiaInit specWeth lp buyer owner; let sFot0 := mkPremiaInit specFot100Bps lp buyer owner
  let s1 : PremiaBlueWorld := { s0 with vaultCash := 1000, vaultTotalAssets := 1000, vaultTotalShares := 1000, vaultShares := updAddr s0.vaultShares lp 1000, userBal := updAddr s0.userBal lp 0 }
  let s2 : PremiaBlueWorld := { s1 with vaultCash := 250, vaultTotalAssets := 1050, vaultLockedAssets := 800, poolEscrow := 800, vaultShort := 8, totalLong := 8, userLongBal := updAddr s1.userLongBal buyer 8, userBal := updAddr s1.userBal buyer 950 }
  let s3 : PremiaBlueWorld := { s2 with expired := true, payoffPerUnit := 60 }
  let s4 : PremiaBlueWorld := { s3 with poolEscrow := 320, totalLong := 0, userLongBal := updAddr s3.userLongBal buyer 0, userBal := updAddr s3.userBal buyer 1430 }
  let s5 : PremiaBlueWorld := { s4 with poolEscrow := 0, vaultShort := 0, vaultLockedAssets := 0, vaultCash := 570, vaultTotalAssets := 570 }
  let s6 : PremiaBlueWorld := { s5 with vaultCash := 70, vaultTotalAssets := 70, vaultTotalShares := 123, vaultShares := updAddr s5.vaultShares lp 123, userBal := updAddr s5.userBal lp 500 }
  let sFot1 : PremiaBlueWorld := { sFot0 with poolEscrow := 990, externalShort := 10, totalLong := 10, userShortBal := updAddr sFot0.userShortBal lp 10, userLongBal := updAddr sFot0.userLongBal lp 10, userBal := updAddr sFot0.userBal lp 0 }
  refine ⟨lp, buyer, owner, s1, s2, s3, s4, s5, s6, sFot1, ⟨by decide, by decide, fun _ => rfl, rfl, fun _ => ⟨by decide, rfl⟩⟩,
    by simp [s0, s1, mkPremiaInit, stepVault, specWeth, deliveredAmount, lp],
    by simp [s1, s2, s0, mkPremiaInit, stepVault, specWeth, deliveredAmount, updAddr, lp, buyer, addr],
    by simp [s2, stepVault], by simp [s2, s3, s1, s0, mkPremiaInit, stepPool],
    by simp [s3, s4, s2, s1, s0, mkPremiaInit, stepPool, specWeth, deliveredAmount, updAddr, buyer],
    by simp [s4, s5, s3, s2, s1, s0, mkPremiaInit, stepVault, specWeth, deliveredAmount], rfl, rfl, rfl,
    by simp [s5, s6, s4, s3, s2, s1, s0, mkPremiaInit, stepVault, specWeth, deliveredAmount, updAddr, lp, buyer, addr],
    fun h => by rcases h with ⟨hF, _⟩; simp [mkPremiaInit, specFot100Bps] at hF,
    by simp [sFot0, sFot1, mkPremiaInit, stepPool, specFot100Bps, deliveredAmount, lp], rfl, rfl,
    by simp [sFot1, sFot0, mkPremiaInit, stepPool, updAddr, lp]⟩
end Evm.Protocols.PremiaBlue
