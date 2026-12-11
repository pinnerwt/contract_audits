/-
  Evm/Protocols/TraderJoeLB/Global.lean — Formal Model & Verification of Trader Joe Liquidity Book V2.1
  Verbatim Lean 4 translation of `LBPair.sol` & `BinHelper.sol` (`traderjoe-xyz/joe-v2`):
  `swap` (`LBPair.sol:493-579`), `flashLoan` (`LBPair.sol:589-633`), `mint` (`LBPair.sol:651-689`),
  `burn` (`LBPair.sol:700-758`), `collectProtocolFees` (`LBPair.sol:764-786`), and discrete-bin
  constant-sum math `L = P * x + y` (`BinHelper.sol:40-152,225-279`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.TraderJoeLB
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Multi-Account Discrete-Bin Pair State (`LBPair.sol:63-73,162-206`) -/
structure JoeLBWorld where
  binReserveX  : Nat            -- `_bins[activeId].decodeX()` (`LBPair.sol:68,184`)
  binReserveY  : Nat            -- `_bins[activeId].decodeY()` (`LBPair.sol:68,184`)
  protocolFeeX : Nat            -- `_protocolFees.decodeX()` (`LBPair.sol:66,205`)
  protocolFeeY : Nat            -- `_protocolFees.decodeY()` (`LBPair.sol:66,205`)
  binPrice     : Nat            -- `activeId.getPriceFromId(binStep)` (`LBPair.sol:349`)
  binSupply    : Nat            -- `totalSupply(activeId)` (`LBPair.sol:727,1077`)
  actualBalX   : Nat            -- `_tokenX().balanceOf(address(this))` (`BinHelper.sol:291,304`)
  actualBalY   : Nat            -- `_tokenY().balanceOf(address(this))` (`BinHelper.sol:291,317`)
  userShares   : Address → Nat  -- multi-account LBToken bin balances (`LBPair.sol:729,1051`)
  userBalX     : Address → Nat  -- multi-account external token X balances
  userBalY     : Address → Nat  -- multi-account external token Y balances
  tokenX       : TokenSpec      -- `_tokenX()` (`LBPair.sol:903`)
  tokenY       : TokenSpec      -- `_tokenY()` (`LBPair.sol:911`)

/-- Discrete-bin constant-sum liquidity `L = P * x + y` (`BinHelper.sol:118-152`) & fee floor (`LBPair.sol:774`). -/
@[inline] def updNat (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
def binLiquidity (s : JoeLBWorld) : Nat := s.binPrice * s.binReserveX + s.binReserveY
def feeOne (n : Nat) : Nat := if n > 0 then 1 else 0

/-! ### 2. Raw Subsystem A: Swap & FlashLoan (`LBPair.sol:493-633`, `BinHelper.sol:225-279`) -/
inductive SwapFlashAction where
  | swapForY (caller to : Address) (amountInX feeX pFeeX : Nat)
  | swapForX (caller to : Address) (amountInY feeY pFeeY : Nat)
  | flashLoan (amtX amtY feeX feeY repaidX repaidY : Nat)
  | rebaseNegativeX (loss : Nat) | rebaseNegativeY (loss : Nat)

def stepSwapFlash (s : JoeLBWorld) (act : SwapFlashAction) : RuntimeResult JoeLBWorld :=
  match act with
  | .swapForY caller to amountInX feeX pFeeX =>
    if amountInX == 0 then .error (.Revert "LBPair__InsufficientAmountIn")              -- :502
    else if amountInX > s.userBalX caller then .error (.Revert "ERC20: insufficient balance")
    else if feeX > amountInX || pFeeX > feeX then .error (.Revert "LBPair__InvalidFee") -- :529
    else
      let amountOutY := min ((amountInX - feeX) * s.binPrice) s.binReserveY             -- `BinHelper.sol:262,265`
      if amountOutY == 0 then .error (.Revert "LBPair__InsufficientAmountOut")          -- :562
      else if amountOutY > s.actualBalY then .error (.Revert "TokenHelper__TransferFailed") -- :571
      else .ok { s with
        binReserveX := s.binReserveX + (amountInX - pFeeX), binReserveY := s.binReserveY - amountOutY,
        protocolFeeX := s.protocolFeeX + pFeeX, actualBalX := s.actualBalX + deliveredAmount s.tokenX amountInX,
        actualBalY := s.actualBalY - amountOutY, userBalX := updNat s.userBalX caller (s.userBalX caller - amountInX),
        userBalY := updNat s.userBalY to (s.userBalY to + deliveredAmount s.tokenY amountOutY) }
  | .swapForX caller to amountInY feeY pFeeY =>
    if amountInY == 0 then .error (.Revert "LBPair__InsufficientAmountIn")              -- :502
    else if s.binPrice == 0 then .error (.Revert "PriceHelper__ZeroPrice")
    else if amountInY > s.userBalY caller then .error (.Revert "ERC20: insufficient balance")
    else if feeY > amountInY || pFeeY > feeY then .error (.Revert "LBPair__InvalidFee") -- :529
    else
      let amountOutX := min ((amountInY - feeY) / s.binPrice) s.binReserveX             -- `BinHelper.sol:263,265`
      if amountOutX == 0 then .error (.Revert "LBPair__InsufficientAmountOut")          -- :562
      else if amountOutX > s.actualBalX then .error (.Revert "TokenHelper__TransferFailed") -- :573
      else .ok { s with
        binReserveX := s.binReserveX - amountOutX, binReserveY := s.binReserveY + (amountInY - pFeeY),
        protocolFeeY := s.protocolFeeY + pFeeY, actualBalX := s.actualBalX - amountOutX,
        actualBalY := s.actualBalY + deliveredAmount s.tokenY amountInY,
        userBalY := updNat s.userBalY caller (s.userBalY caller - amountInY),
        userBalX := updNat s.userBalX to (s.userBalX to + deliveredAmount s.tokenX amountOutX) }
  | .flashLoan amtX amtY feeX feeY repaidX repaidY =>                                   -- `LBPair.sol:589-633`
    if amtX == 0 && amtY == 0 then .error (.Revert "LBPair__ZeroBorrowAmount")          -- :592
    else if amtX > s.actualBalX || amtY > s.actualBalY then .error (.Revert "TokenHelper__TransferFailed")
    else
      let balAfterX := s.actualBalX - amtX + deliveredAmount s.tokenX repaidX           -- :619
      let balAfterY := s.actualBalY - amtY + deliveredAmount s.tokenY repaidY
      let resBeforeX := s.binReserveX + s.protocolFeeX; let resBeforeY := s.binReserveY + s.protocolFeeY -- :596
      if balAfterX < resBeforeX + feeX || balAfterY < resBeforeY + feeY then
        .error (.Revert "LBPair__FlashLoanInsufficientAmount")                          -- :621
      else .ok { s with
        protocolFeeX := s.protocolFeeX + (balAfterX - resBeforeX),                      -- :623,626
        protocolFeeY := s.protocolFeeY + (balAfterY - resBeforeY), actualBalX := balAfterX, actualBalY := balAfterY }
  | .rebaseNegativeX loss =>
    if loss > 0 && !s.tokenX.flags.isRebasing then .error (.Revert "NotRebasing")
    else .ok { s with actualBalX := s.actualBalX - loss }
  | .rebaseNegativeY loss =>
    if loss > 0 && !s.tokenY.flags.isRebasing then .error (.Revert "NotRebasing")
    else .ok { s with actualBalY := s.actualBalY - loss }

/-! ### 3. Raw Subsystem B: Mint, Burn & CollectProtocolFees (`LBPair.sol:651-786`) -/
inductive MintBurnFeeAction where
  | mint (caller to : Address) (amtX amtY : Nat) | burn (caller to : Address) (sharesToBurn : Nat)
  | collectProtocolFees (recipient : Address)

def stepMintBurnFee (s : JoeLBWorld) (act : MintBurnFeeAction) : RuntimeResult JoeLBWorld :=
  match act with
  | .mint caller to amtX amtY =>                                                        -- `LBPair.sol:651-689`
    if amtX == 0 && amtY == 0 then .error (.Revert "LBPair__ZeroShares")                -- :1108
    else if amtX > s.userBalX caller || amtY > s.userBalY caller then .error (.Revert "ERC20: insufficient balance")
    else
      let userLiq := s.binPrice * amtX + amtY; let binLiq := binLiquidity s             -- `BinHelper.sol:79,82`
      let shares  := if binLiq == 0 || s.binSupply == 0 then userLiq else userLiq * s.binSupply / binLiq
      if shares == 0 then .error (.Revert "LBPair__ZeroShares")                         -- :1108
      else .ok { s with
        binReserveX := s.binReserveX + amtX, binReserveY := s.binReserveY + amtY, binSupply := s.binSupply + shares,
        actualBalX := s.actualBalX + deliveredAmount s.tokenX amtX,
        actualBalY := s.actualBalY + deliveredAmount s.tokenY amtY,
        userShares := updNat s.userShares to (s.userShares to + shares),
        userBalX := updNat s.userBalX caller (s.userBalX caller - amtX),
        userBalY := updNat s.userBalY caller (s.userBalY caller - amtY) }
  | .burn caller to sharesToBurn =>                                                     -- `LBPair.sol:700-758`
    if sharesToBurn == 0 then .error (.Revert "LBPair__ZeroAmount")                     -- :724
    else if sharesToBurn > s.userShares caller || sharesToBurn > s.binSupply then
      .error (.Revert "LBToken__BurnExceedsBalance")                                    -- :729
    else
      let outX := sharesToBurn * s.binReserveX / s.binSupply; let outY := sharesToBurn * s.binReserveY / s.binSupply
      if outX == 0 && outY == 0 then .error (.Revert "LBPair__ZeroAmountsOut")          -- :733
      else if outX > s.actualBalX || outY > s.actualBalY then .error (.Revert "TokenHelper__TransferFailed")
      else .ok { s with
        binReserveX := s.binReserveX - outX, binReserveY := s.binReserveY - outY, binSupply := s.binSupply - sharesToBurn,
        actualBalX := s.actualBalX - outX, actualBalY := s.actualBalY - outY,
        userShares := updNat s.userShares caller (s.userShares caller - sharesToBurn),
        userBalX := updNat s.userBalX to (s.userBalX to + deliveredAmount s.tokenX outX),
        userBalY := updNat s.userBalY to (s.userBalY to + deliveredAmount s.tokenY outY) }
  | .collectProtocolFees recipient =>                                                   -- `LBPair.sol:764-786`
    let colX := s.protocolFeeX - feeOne s.protocolFeeX; let colY := s.protocolFeeY - feeOne s.protocolFeeY -- :774,776
    if colX == 0 && colY == 0 then .ok s                                                -- :778
    else if colX > s.actualBalX || colY > s.actualBalY then .error (.Revert "TokenHelper__TransferFailed")
    else .ok { s with
      protocolFeeX := feeOne s.protocolFeeX, protocolFeeY := feeOne s.protocolFeeY,     -- :779
      actualBalX := s.actualBalX - colX, actualBalY := s.actualBalY - colY,             -- :784
      userBalX := updNat s.userBalX recipient (s.userBalX recipient + deliveredAmount s.tokenX colX),
      userBalY := updNat s.userBalY recipient (s.userBalY recipient + deliveredAmount s.tokenY colY) }

/-! ### 4. Wrapper-Free Composed System, Solvency & Constant-Sum Invariants -/
def GlobalInv (s : JoeLBWorld) : Prop :=
  isSafeErc20 s.tokenX ∧ isSafeErc20 s.tokenY ∧ s.binPrice > 0 ∧
  s.actualBalX ≥ s.binReserveX + s.protocolFeeX ∧ s.actualBalY ≥ s.binReserveY + s.protocolFeeY
abbrev joeLBSystem := compose2 GlobalInv stepSwapFlash stepMintBurnFee
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepSwapFlash_preserves_inv (s : JoeLBWorld) (act : SwapFlashAction) (s' : JoeLBWorld)
    (hInv : GlobalInv s) (hStep : stepSwapFlash s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSX, hSY, hP, hBalX, hBalY⟩; cases act with
  | swapForY caller to amountInX feeX pFeeX =>
    unfold stepSwapFlash at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨hFee, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hDelX := safeErc20_exact_delivery s.tokenX amountInX hSX; simp at hFee
    exact ⟨hSX, hSY, hP, by dsimp only; omega, by dsimp only; omega⟩
  | swapForX caller to amountInY feeY pFeeY =>
    unfold stepSwapFlash at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hFee, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hDelY := safeErc20_exact_delivery s.tokenY amountInY hSY; simp at hFee
    exact ⟨hSX, hSY, hP, by dsimp only; omega, by dsimp only; omega⟩
  | flashLoan amtX amtY feeX feeY repaidX repaidY =>
    unfold stepSwapFlash at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨hRep, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hRep
    exact ⟨hSX, hSY, hP, by dsimp only; omega, by dsimp only; omega⟩
  | rebaseNegativeX loss =>
    unfold stepSwapFlash at hStep; have ⟨hReb, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    rcases hSX with ⟨hf, hnr, hc, hb⟩; have hl0 : loss = 0 := by simp [hnr] at hReb; omega
    subst hl0; exact ⟨⟨hf, hnr, hc, hb⟩, hSY, hP, by simpa using hBalX, hBalY⟩
  | rebaseNegativeY loss =>
    unfold stepSwapFlash at hStep; have ⟨hReb, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    rcases hSY with ⟨hf, hnr, hc, hb⟩; have hl0 : loss = 0 := by simp [hnr] at hReb; omega
    subst hl0; exact ⟨hSX, ⟨hf, hnr, hc, hb⟩, hP, hBalX, by simpa using hBalY⟩

theorem stepMintBurnFee_preserves_inv (s : JoeLBWorld) (act : MintBurnFeeAction) (s' : JoeLBWorld)
    (hInv : GlobalInv s) (hStep : stepMintBurnFee s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hSX, hSY, hP, hBalX, hBalY⟩; cases act with
  | mint caller to amtX amtY =>
    unfold stepMintBurnFee at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    have hDelX := safeErc20_exact_delivery s.tokenX amtX hSX; have hDelY := safeErc20_exact_delivery s.tokenY amtY hSY
    exact ⟨hSX, hSY, hP, by dsimp only; omega, by dsimp only; omega⟩
  | burn caller to sharesToBurn =>
    unfold stepMintBurnFee at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hSh, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; simp at hSh
    have hOutX : sharesToBurn * s.binReserveX / s.binSupply ≤ s.binReserveX := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hSh.2)
    have hOutY : sharesToBurn * s.binReserveY / s.binSupply ≤ s.binReserveY := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hSh.2)
    exact ⟨hSX, hSY, hP, by dsimp only; omega, by dsimp only; omega⟩
  | collectProtocolFees recipient =>
    unfold stepMintBurnFee at hStep; dsimp only at hStep; split at hStep
    · injection hStep with hs'; subst hs'; exact ⟨hSX, hSY, hP, hBalX, hBalY⟩
    · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      have hx : feeOne s.protocolFeeX ≤ s.protocolFeeX := by unfold feeOne; split <;> omega
      have hy : feeOne s.protocolFeeY ≤ s.protocolFeeY := by unfold feeOne; split <;> omega
      exact ⟨hSX, hSY, hP, by dsimp only; omega, by dsimp only; omega⟩

/-- **(a1) Bin-Reserve & Protocol-Fee Solvency (`traderjoe_bin_solvency_inductive`)**. -/
theorem traderjoe_bin_solvency_inductive : ∀ s, Reachable joeLBSystem s → GlobalInv s :=
  compose2_inductive_invariant GlobalInv GlobalInv stepSwapFlash stepMintBurnFee
    (fun _ h => h) stepSwapFlash_preserves_inv stepMintBurnFee_preserves_inv

/-- **(a2) Bin Constant-Sum Monotonicity (`traderjoe_swap_preserves_bin_liquidity`)**:
    On both `swapForY` and `swapForX`, `binPrice * binReserveX + binReserveY` is non-decreasing. -/
theorem traderjoe_swap_preserves_bin_liquidity (s s' : JoeLBWorld) :
    (∀ caller to a f pf, stepSwapFlash s (.swapForY caller to a f pf) = .ok s' → binLiquidity s' ≥ binLiquidity s) ∧
    (∀ caller to a f pf, stepSwapFlash s (.swapForX caller to a f pf) = .ok s' → binLiquidity s' ≥ binLiquidity s) := by
  constructor
  · intro caller to a f pf hStep; unfold stepSwapFlash at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hFee, hStep⟩ := ite_err_eq_ok hStep; dsimp only at hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; simp at hFee; unfold binLiquidity; dsimp only
    have hOutLe : min ((a - f) * s.binPrice) s.binReserveY ≤ s.binPrice * (a - pf) := by
      have h1 := Nat.min_le_left ((a - f) * s.binPrice) s.binReserveY
      have h2 : (a - f) * s.binPrice ≤ (a - pf) * s.binPrice := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm (a - pf)] at h2; exact Nat.le_trans h1 h2
    have hOutRes := Nat.min_le_right ((a - f) * s.binPrice) s.binReserveY; rw [Nat.mul_add]; omega
  · intro caller to a f pf hStep; unfold stepSwapFlash at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hFee, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; simp at hFee; unfold binLiquidity; dsimp only
    have hMulDiv := Nat.mul_div_le (a - f) s.binPrice
    have hOutLe : s.binPrice * min ((a - f) / s.binPrice) s.binReserveX ≤ a - pf := by
      have h1 := Nat.mul_le_mul_left s.binPrice (Nat.min_le_left ((a - f) / s.binPrice) s.binReserveX); omega
    have hOutRes := Nat.min_le_right ((a - f) / s.binPrice) s.binReserveX; rw [Nat.mul_sub]; omega

/-! ### 5. Real Seam Counterexample: FoT & Rebasing Token Shortfall (`LBPair.sol:677,753`, `BinHelper.sol:304`) -/
def specFotX : TokenSpec := { tokenAddr := addr 0xF071, flags := { feeBps := 100 } }
/-- **(b) Real Seam / Counterexample Theorem**: FoT `tokenX` (`feeBps = 100`) on `mint` and
    rebasing `tokenX` (`specStEth`) negative rebase both break `actualBalX ≥ binReserveX + protocolFeeX`. -/
theorem counterexample_traderjoe_fot_shortfall_seam :
    (∃ s0 s1 : JoeLBWorld, s0.tokenX = specFotX ∧ s0.actualBalX = s0.binReserveX + s0.protocolFeeX ∧
      stepMintBurnFee s0 (.mint (addr 1) (addr 1) 100 0) = .ok s1 ∧ s1.actualBalX < s1.binReserveX + s1.protocolFeeX ∧
      stepMintBurnFee s1 (.burn (addr 1) (addr 1) 100) = .error (.Revert "TokenHelper__TransferFailed")) ∧
    (∃ r0 r1 : JoeLBWorld, r0.tokenX = specStEth ∧ r0.actualBalX = r0.binReserveX + r0.protocolFeeX ∧
      stepSwapFlash r0 (.rebaseNegativeX 1) = .ok r1 ∧ r1.actualBalX < r1.binReserveX + r1.protocolFeeX ∧
      stepMintBurnFee r1 (.burn (addr 1) (addr 1) 100) = .error (.Revert "TokenHelper__TransferFailed")) := by
  constructor
  · let s0 : JoeLBWorld :=
      { binReserveX := 0, binReserveY := 0, protocolFeeX := 0, protocolFeeY := 0, binPrice := 1, binSupply := 0,
        actualBalX := 0, actualBalY := 0, userShares := fun _ => 0, userBalX := updNat (fun _ => 0) (addr 1) 100,
        userBalY := fun _ => 0, tokenX := specFotX, tokenY := specWeth }
    let s1 : JoeLBWorld :=
      { s0 with binReserveX := 100, binSupply := 100, actualBalX := 99,
                userShares := updNat s0.userShares (addr 1) 100,
                userBalX := updNat s0.userBalX (addr 1) 0, userBalY := updNat s0.userBalY (addr 1) 0 }
    refine ⟨s0, s1, rfl, rfl, by simp [stepMintBurnFee, s0, s1, specFotX, specWeth, deliveredAmount, binLiquidity, updNat],
      by simp [s1, s0], by simp [stepMintBurnFee, s1, s0, updNat]⟩
  · let r0 : JoeLBWorld :=
      { binReserveX := 100, binReserveY := 0, protocolFeeX := 0, protocolFeeY := 0, binPrice := 1, binSupply := 100,
        actualBalX := 100, actualBalY := 0, userShares := updNat (fun _ => 0) (addr 1) 100, userBalX := fun _ => 0,
        userBalY := fun _ => 0, tokenX := specStEth, tokenY := specWeth }
    let r1 : JoeLBWorld := { r0 with actualBalX := 99 }
    refine ⟨r0, r1, rfl, rfl, by simp [stepSwapFlash, r0, r1, specStEth], by simp [r1, r0],
      by simp [stepMintBurnFee, r1, r0, updNat]⟩

end Evm.Protocols.TraderJoeLB
