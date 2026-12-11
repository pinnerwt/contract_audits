/-
  Evm/Protocols/OzErc4626/Global.lean — Formal Verification of OpenZeppelin ERC-4626 (`ERC4626.sol`, v5.7.0)
  Audited Solidity (`/home/pgi/trading/audits/evm-next105/oz-gov/contracts/token/ERC20/extensions/ERC4626.sol`):
    - `totalAssets()` (`L135-137`), `maxWithdraw`/`maxRedeem` (`L160-167`), `preview*` (`L170-187`)
    - `deposit`/`mint`/`withdraw`/`redeem` (`L190-235`), `_deposit`/`_withdraw` (`L254-292`)
    - `_convertToShares` (`L240-242`), `_convertToAssets` (`L247-249`), `_decimalsOffset` (`L324-326`)
  Composes raw `stepDepositWithdraw` + `stepDonate` via `compose2_inductive_invariant` (zero wrapper guards).
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.OzErc4626
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20

inductive VaultAccount where | alice | bob | attacker deriving DecidableEq, Repr, Inhabited

/-- Global OpenZeppelin ERC-4626 Vault state (`ERC4626.sol:79-80, 135-137, 240-249, 324-326`). -/
structure Erc4626World where
  totalAssets       : Nat                -- `IERC20(asset()).balanceOf(address(this))` (`L136`)
  totalSupply       : Nat                -- `ERC20.totalSupply()` (`L241, 248`)
  decimalsOffsetPow : Nat                -- `10 ** _decimalsOffset()` (`L241, 248, 324-326`; default `10^0 = 1`)
  userShares        : VaultAccount → Nat -- `ERC20.balanceOf(u)` (`L166`)
  asset             : TokenSpec          -- Immutable `_asset` (`L79, 115`)

def sumShares (f : VaultAccount → Nat) : Nat := f .alice + f .bob + f .attacker
def updAcc (f : VaultAccount → Nat) (a : VaultAccount) (v : Nat) : VaultAccount → Nat :=
  fun x => if x == a then v else f x

/-- Verbatim `Math.mulDiv` Floor / Ceil (`ERC4626.sol:7, 77`). -/
def mulDivFloor (x y d : Nat) : Nat := (x * y) / d
def mulDivCeil  (x y d : Nat) : Nat := (x * y + d - 1) / d

/-- Verbatim `_convertToShares` (`L240-242`) & `_convertToAssets` (`L247-249`). -/
def convertToSharesFloor (s : Erc4626World) (assets : Nat) : Nat :=
  mulDivFloor assets (s.totalSupply + s.decimalsOffsetPow) (s.totalAssets + 1)
def convertToSharesCeil (s : Erc4626World) (assets : Nat) : Nat :=
  mulDivCeil assets (s.totalSupply + s.decimalsOffsetPow) (s.totalAssets + 1)
def convertToAssetsFloor (s : Erc4626World) (shares : Nat) : Nat :=
  mulDivFloor shares (s.totalAssets + 1) (s.totalSupply + s.decimalsOffsetPow)
def convertToAssetsCeil (s : Erc4626World) (shares : Nat) : Nat :=
  mulDivCeil shares (s.totalAssets + 1) (s.totalSupply + s.decimalsOffsetPow)

/-- Verbatim ERC-4626 preview & max views (`ERC4626.sol:160-187`). -/
def previewDeposit  (s : Erc4626World) (assets : Nat) : Nat := convertToSharesFloor s assets -- `L170-172`
def previewMint     (s : Erc4626World) (shares : Nat) : Nat := convertToAssetsCeil  s shares -- `L175-177`
def previewWithdraw (s : Erc4626World) (assets : Nat) : Nat := convertToSharesCeil  s assets -- `L180-182`
def previewRedeem   (s : Erc4626World) (shares : Nat) : Nat := convertToAssetsFloor s shares -- `L185-187`
def maxRedeem       (s : Erc4626World) (owner : VaultAccount) : Nat := s.userShares owner    -- `L165-167`
def maxWithdraw     (s : Erc4626World) (owner : VaultAccount) : Nat := previewRedeem s (maxRedeem s owner) -- `L160-162`

inductive VaultAction where
  | deposit (caller : VaultAccount) (assets : Nat) | mint (caller : VaultAccount) (shares : Nat)
  | withdraw (caller : VaultAccount) (assets : Nat) | redeem (caller : VaultAccount) (shares : Nat)
  | transfer (sender recipient : VaultAccount) (amount : Nat)
  deriving DecidableEq, Repr
inductive DonateAction where | directTransfer (amount : Nat) deriving DecidableEq, Repr

/-- Subsystem A: raw ERC-4626 `deposit`, `mint`, `withdraw`, `redeem`, and `ERC20.transfer` (`L190-235, 254-292`). -/
def stepDepositWithdraw (s : Erc4626World) (act : VaultAction) : RuntimeResult Erc4626World :=
  match act with
  | .deposit caller assets =>
      let shares := previewDeposit s assets
      .ok { s with totalAssets := s.totalAssets + deliveredAmount s.asset assets, totalSupply := s.totalSupply + shares
                   userShares := updAcc s.userShares caller (s.userShares caller + shares) }
  | .mint caller shares =>
      let assets := previewMint s shares
      .ok { s with totalAssets := s.totalAssets + deliveredAmount s.asset assets, totalSupply := s.totalSupply + shares
                   userShares := updAcc s.userShares caller (s.userShares caller + shares) }
  | .withdraw caller assets =>
      if assets > maxWithdraw s caller then .error (.Revert "ERC4626ExceededMaxWithdraw")
      else
        let shares := previewWithdraw s assets
        .ok { s with totalAssets := s.totalAssets - assets, totalSupply := s.totalSupply - shares
                     userShares := updAcc s.userShares caller (s.userShares caller - shares) }
  | .redeem caller shares =>
      if shares > maxRedeem s caller then .error (.Revert "ERC4626ExceededMaxRedeem")
      else
        let assets := previewRedeem s shares
        .ok { s with totalAssets := s.totalAssets - assets, totalSupply := s.totalSupply - shares
                     userShares := updAcc s.userShares caller (s.userShares caller - shares) }
  | .transfer sender recipient amount =>
      if amount > s.userShares sender then .error .InsufficientBalance
      else if sender == recipient then .ok s
      else .ok { s with userShares := updAcc (updAcc s.userShares sender (s.userShares sender - amount))
                                             recipient (s.userShares recipient + amount) }

/-- Subsystem B: raw direct ERC-20 donation to the vault address (`ERC4626.sol:22-24, 135-137`). -/
def stepDonate (s : Erc4626World) (act : DonateAction) : RuntimeResult Erc4626World :=
  match act with
  | .directTransfer amount =>
      .ok { s with totalAssets := s.totalAssets + deliveredAmount s.asset amount }

/-- Global Rounding-Safe Share Conservation & Virtual Offset Solvency Invariant. -/
def OzErc4626GlobalInv (s : Erc4626World) : Prop :=
  isSafeErc20 s.asset ∧
  s.decimalsOffsetPow ≥ 1 ∧
  s.totalSupply = sumShares s.userShares ∧
  ∀ u : VaultAccount, previewRedeem s (s.userShares u) ≤ s.totalAssets

private theorem userShares_le_sumShares (f : VaultAccount → Nat) (u : VaultAccount) : f u ≤ sumShares f := by
  cases u <;> simp [sumShares] <;> omega
private theorem sumShares_updAcc (f : VaultAccount → Nat) (a : VaultAccount) (v : Nat) :
    sumShares (updAcc f a v) + f a = sumShares f + v := by cases a <;> simp [sumShares, updAcc] <;> omega
private theorem sumShares_sub_add (f : VaultAccount → Nat) (a b : VaultAccount) (amt : Nat) (hle : amt ≤ f a) (hne : a ≠ b) :
    sumShares (updAcc (updAcc f a (f a - amt)) b (f b + amt)) = sumShares f := by
  cases a <;> cases b <;> first | exact absurd rfl hne | (simp [sumShares, updAcc]; omega)
theorem ite_err_eq_ok {α β : Type} {c : Prop} [Decidable c] {e : β} {k : Except β α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) : ¬ c ∧ k = Except.ok x := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

/-- **Virtual Offset Solvency Lemma**: whenever `totalSupply = sumShares userShares` and
    `decimalsOffsetPow ≥ 1`, every user's `previewRedeem (userShares u)` is bounded by `totalAssets`. -/
theorem previewRedeem_le_totalAssets (s : Erc4626World)
    (hOff : s.decimalsOffsetPow ≥ 1) (hSup : s.totalSupply = sumShares s.userShares)
    (u : VaultAccount) : previewRedeem s (s.userShares u) ≤ s.totalAssets := by
  unfold previewRedeem convertToAssetsFloor mulDivFloor
  have hu : s.userShares u ≤ s.totalSupply := by rw [hSup]; exact userShares_le_sumShares s.userShares u
  have h1 : s.userShares u * (s.totalAssets + 1) ≤ s.totalSupply * (s.totalAssets + 1) := Nat.mul_le_mul_right _ hu
  have h2 : s.totalSupply * (s.totalAssets + 1) < (s.totalSupply + s.decimalsOffsetPow) * (s.totalAssets + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hdiv : (s.userShares u * (s.totalAssets + 1)) / (s.totalSupply + s.decimalsOffsetPow) < s.totalAssets + 1 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt h1 h2)
  omega

/-- **Rounding-Safe Withdraw Bound**: if `assets ≤ maxWithdraw s u`, then `previewWithdraw s assets ≤ userShares u`. -/
theorem previewWithdraw_le_userShares (s : Erc4626World) (u : VaultAccount) (assets : Nat)
    (hMax : assets ≤ maxWithdraw s u) : previewWithdraw s assets ≤ s.userShares u := by
  unfold previewWithdraw convertToSharesCeil mulDivCeil
  unfold maxWithdraw maxRedeem previewRedeem convertToAssetsFloor mulDivFloor at hMax
  have hmul1 : assets * (s.totalSupply + s.decimalsOffsetPow) ≤
      ((s.userShares u * (s.totalAssets + 1)) / (s.totalSupply + s.decimalsOffsetPow)) *
        (s.totalSupply + s.decimalsOffsetPow) := Nat.mul_le_mul_right _ hMax
  have hle : assets * (s.totalSupply + s.decimalsOffsetPow) ≤ s.userShares u * (s.totalAssets + 1) :=
    Nat.le_trans hmul1 (Nat.div_mul_le_self _ _)
  have hExp : (s.totalAssets + 1) * (s.userShares u + 1) = s.userShares u * (s.totalAssets + 1) + (s.totalAssets + 1) := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
  have hdiv : (assets * (s.totalSupply + s.decimalsOffsetPow) + (s.totalAssets + 1) - 1) / (s.totalAssets + 1) <
      s.userShares u + 1 := Nat.div_lt_of_lt_mul (by omega)
  omega

theorem stepDepositWithdraw_preserves_inv (s : Erc4626World) (act : VaultAction) (s' : Erc4626World)
    (hInv : OzErc4626GlobalInv s) (hStep : stepDepositWithdraw s act = .ok s') : OzErc4626GlobalInv s' := by
  rcases hInv with ⟨hSafe, hOff, hSup, _⟩
  cases act with
  | deposit caller assets =>
      simp only [stepDepositWithdraw] at hStep; injection hStep with hEq; subst hEq
      have hU := sumShares_updAcc s.userShares caller (s.userShares caller + previewDeposit s assets)
      have hSup' : s.totalSupply + previewDeposit s assets =
          sumShares (updAcc s.userShares caller (s.userShares caller + previewDeposit s assets)) := by omega
      exact ⟨hSafe, hOff, hSup', previewRedeem_le_totalAssets _ hOff hSup'⟩
  | mint caller shares =>
      simp only [stepDepositWithdraw] at hStep; injection hStep with hEq; subst hEq
      have hU := sumShares_updAcc s.userShares caller (s.userShares caller + shares)
      have hSup' : s.totalSupply + shares =
          sumShares (updAcc s.userShares caller (s.userShares caller + shares)) := by omega
      exact ⟨hSafe, hOff, hSup', previewRedeem_le_totalAssets _ hOff hSup'⟩
  | withdraw caller assets =>
      simp only [stepDepositWithdraw] at hStep; rcases ite_err_eq_ok hStep with ⟨hMax, hStep⟩
      injection hStep with hEq; subst hEq
      have hLe := previewWithdraw_le_userShares s caller assets (by omega)
      have hU := sumShares_updAcc s.userShares caller (s.userShares caller - previewWithdraw s assets)
      have hSup' : s.totalSupply - previewWithdraw s assets =
          sumShares (updAcc s.userShares caller (s.userShares caller - previewWithdraw s assets)) := by omega
      exact ⟨hSafe, hOff, hSup', previewRedeem_le_totalAssets _ hOff hSup'⟩
  | redeem caller shares =>
      simp only [stepDepositWithdraw] at hStep; rcases ite_err_eq_ok hStep with ⟨hMax, hStep⟩
      injection hStep with hEq; subst hEq
      have hLe : shares ≤ s.userShares caller := by unfold maxRedeem at hMax; omega
      have hU := sumShares_updAcc s.userShares caller (s.userShares caller - shares)
      have hSup' : s.totalSupply - shares =
          sumShares (updAcc s.userShares caller (s.userShares caller - shares)) := by omega
      exact ⟨hSafe, hOff, hSup', previewRedeem_le_totalAssets _ hOff hSup'⟩
  | transfer sender recipient amount =>
      simp only [stepDepositWithdraw] at hStep; rcases ite_err_eq_ok hStep with ⟨hBal, hStep⟩
      by_cases hEqAcc : sender = recipient
      · simp only [hEqAcc, beq_self_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        exact ⟨hSafe, hOff, hSup, previewRedeem_le_totalAssets _ hOff hSup⟩
      · have hNe : (sender == recipient) = false := beq_false_of_ne hEqAcc
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq
        have hSup' := hSup.trans (sumShares_sub_add s.userShares sender recipient amount (by omega) hEqAcc).symm
        exact ⟨hSafe, hOff, hSup', previewRedeem_le_totalAssets _ hOff hSup'⟩

theorem stepDonate_preserves_inv (s : Erc4626World) (act : DonateAction) (s' : Erc4626World)
    (hInv : OzErc4626GlobalInv s) (hStep : stepDonate s act = .ok s') : OzErc4626GlobalInv s' := by
  rcases hInv with ⟨hSafe, hOff, hSup, _⟩
  cases act with
  | directTransfer amount =>
      simp only [stepDonate] at hStep; injection hStep with hEq; subst hEq
      exact ⟨hSafe, hOff, hSup, previewRedeem_le_totalAssets _ hOff hSup⟩

def ozErc4626System (init : Erc4626World → Prop) : EvmSystem Erc4626World (Action2 VaultAction DonateAction) :=
  compose2 init stepDepositWithdraw stepDonate

/-- **Theorem 1 (Rounding-Safe Share Conservation & Virtual Offset Solvency — Wrapper-Free Composition)**:
    Under arbitrary interleaving of `stepDepositWithdraw` and `stepDonate` with `isSafeErc20`,
    `totalSupply = sumShares userShares` and `previewRedeem (userShares u) ≤ totalAssets` hold inductively. -/
theorem oz_erc4626_solvency_inductive (init : Erc4626World → Prop)
    (hInit : ∀ s, init s → OzErc4626GlobalInv s) :
    ∀ s, Reachable (ozErc4626System init) s → OzErc4626GlobalInv s :=
  compose2_inductive_invariant init OzErc4626GlobalInv stepDepositWithdraw stepDonate
    hInit stepDepositWithdraw_preserves_inv stepDonate_preserves_inv

/-- **General Offset-6 Donation Lower Bound**: rounding `victimDeposit` to `0` shares requires
    `totalAssets ≥ victimDeposit * decimalsOffsetPow` (so `offset ≥ 6` forces `≥ 10^6 * victimDeposit`). -/
theorem zero_shares_requires_offset_multiple (s : Erc4626World) (victimDeposit : Nat)
    (hZero : previewDeposit s victimDeposit = 0) :
    s.totalAssets ≥ victimDeposit * s.decimalsOffsetPow := by
  unfold previewDeposit convertToSharesFloor mulDivFloor at hZero
  by_cases hGe : s.totalAssets ≥ victimDeposit * s.decimalsOffsetPow
  · exact hGe
  · have h1 : s.totalAssets + 1 ≤ victimDeposit * s.decimalsOffsetPow := by omega
    have h2 : victimDeposit * s.decimalsOffsetPow ≤ victimDeposit * (s.totalSupply + s.decimalsOffsetPow) :=
      Nat.mul_le_mul_left victimDeposit (by omega)
    have hPos : (victimDeposit * (s.totalSupply + s.decimalsOffsetPow)) / (s.totalAssets + 1) ≥ 1 :=
      Nat.div_pos (Nat.le_trans h1 h2) (by omega)
    omega

/-- Concrete empty vaults with default `_decimalsOffset() = 0` (`1`) vs hardened `_decimalsOffset() = 6` (`10^6`). -/
def witnessVaultOffset0 : Erc4626World :=
  { totalAssets := 0, totalSupply := 0, decimalsOffsetPow := 1
    userShares := fun _ => 0, asset := Evm.Protocols.TokenRisk.specWeth }
def witnessVaultOffset6 : Erc4626World :=
  { totalAssets := 0, totalSupply := 0, decimalsOffsetPow := 1_000_000
    userShares := fun _ => 0, asset := Evm.Protocols.TokenRisk.specWeth }

/-- **Theorem 2 (Counterexample — Default `_decimalsOffset() = 0` Donation Rounding Seam vs `offset = 6`)**:
    With default `_decimalsOffset() = 0` (`decimalsOffsetPow = 1`), attacker deposits `1` wei and directly
    donates `2 * 1000` to round victim's `1000`-wei deposit to **0 shares**, whereas with `offset = 6`
    (`decimalsOffsetPow = 10^6`), the exact same `2 * 1000` donation yields `999_000 > 0` shares for the
    victim and bounds attacker redemption strictly below donation cost (`1001 < 2001`). -/
theorem counterexample_oz_erc4626_offset0_donation_seam :
    ∃ s1 s2 s3 t1 t2 t3,
      stepDepositWithdraw witnessVaultOffset0 (.deposit .attacker 1) = .ok s1 ∧
      stepDonate s1 (.directTransfer (2 * 1000)) = .ok s2 ∧
      stepDepositWithdraw s2 (.deposit .alice 1000) = .ok s3 ∧
      s3.userShares .alice = 0 ∧ s3.totalAssets = 3001 ∧
      stepDepositWithdraw witnessVaultOffset6 (.deposit .attacker 1) = .ok t1 ∧
      stepDonate t1 (.directTransfer (2 * 1000)) = .ok t2 ∧
      stepDepositWithdraw t2 (.deposit .alice 1000) = .ok t3 ∧
      t3.userShares .alice = 999_000 ∧ t3.userShares .alice > 0 ∧
      previewRedeem t3 (t3.userShares .attacker) < 2 * 1000 + 1 := by
  refine ⟨
    { witnessVaultOffset0 with totalAssets := 1, totalSupply := 1, userShares := updAcc (fun _ => 0) .attacker 1 },
    { witnessVaultOffset0 with totalAssets := 2001, totalSupply := 1, userShares := updAcc (fun _ => 0) .attacker 1 },
    { witnessVaultOffset0 with totalAssets := 3001, totalSupply := 1, userShares := updAcc (updAcc (fun _ => 0) .attacker 1) .alice 0 },
    { witnessVaultOffset6 with totalAssets := 1, totalSupply := 1_000_000, userShares := updAcc (fun _ => 0) .attacker 1_000_000 },
    { witnessVaultOffset6 with totalAssets := 2001, totalSupply := 1_000_000, userShares := updAcc (fun _ => 0) .attacker 1_000_000 },
    { witnessVaultOffset6 with totalAssets := 3001, totalSupply := 1_999_000, userShares := updAcc (updAcc (fun _ => 0) .attacker 1_000_000) .alice 999_000 },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end Evm.Protocols.OzErc4626
