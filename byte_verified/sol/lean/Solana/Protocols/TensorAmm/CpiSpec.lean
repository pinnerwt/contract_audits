/-
  Solana/Protocols/TensorAmm/CpiSpec.lean — Caller-Facing CPI Hoare Specifications
  Reusable CPI contract theorems for external Solana protocols integrating with
  Tensor AMM (`TAMM6ub33ij1mbetoMyVBLeKY5iP41i4UPUJQGkhfsg`).

  Exports:
    - Pinned `FeatureSet.v2` (`TENSOR_AMM_FEATURES`)
    - `cpi_buyNft_spec`: `PoolInv` preservation, `nftsHeld` decrement, `priceOffset + 1`,
      frame condition on unrelated accounts `u ≠ taker ∧ u ≠ OWNER_PK`
    - `cpi_sellNftTradePool_spec`: `PoolInv` preservation, `nftsHeld` increment, `priceOffset - 1`,
      frame condition on unrelated accounts `u ≠ taker`
    - `cpi_withdrawSol_spec`: `PoolInv` preservation, exact SOL withdrawal, expiry-independent liveness,
      frame condition on `u ≠ OWNER_PK`
    - `TokenRiskProfile` classification for Tensor AMM (`legacy/*` & `t22/*` via `validate_mint`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.TensorAmm.Global

namespace Solana.Protocols.TensorAmm.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.TensorAmm

/-- Pinned target `FeatureSet` for Tensor AMM (`SBPFv2+`). -/
def TENSOR_AMM_FEATURES : FeatureSet := FeatureSet.v2

/--
  **CPI Spec 1 (`cpi::buy_nft`)**:
  Invoking `buyNft` from a state satisfying `PoolInv`:
    1. Preserves `PoolInv` (including `GlobalVaultSolvency`);
    2. Decrements `nftsHeld` by 1 and increments `priceOffset` & `takerBuyCount` by 1;
    3. Credits `taker` with 1 NFT;
    4. **Frame Condition**: leaves every unrelated account `u ≠ taker ∧ u ≠ OWNER_PK` untouched.
-/
theorem cpi_buyNft_spec
    {s s' : TensorAmmState} {taker u : Pubkey} {maxAmount creatorsFee : Nat}
    (hInv    : PoolInv s)
    (hNeTkr  : u ≠ taker)
    (hNeOwn  : u ≠ OWNER_PK)
    (hOk     : stepTaker s (.buyNft taker maxAmount creatorsFee) = .ok s') :
    PoolInv s' ∧
    s'.nftsHeld = s.nftsHeld - 1 ∧
    s'.priceOffset = s.priceOffset + 1 ∧
    s'.takerBuyCount = s.takerBuyCount + 1 ∧
    s'.userNfts taker = s.userNfts taker + 1 ∧
    s'.userSol u = s.userSol u ∧
    s'.userNfts u = s.userNfts u := by
  have hInv' := stepTaker_preserves_inv hInv hOk
  simp only [stepTaker] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hP : currentPrice s.config s.priceOffset .buy with
  | error e => simp [hP] at hOk
  | ok price =>
    simp only [hP] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    refine ⟨hInv', rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [updateBal]
    · simp [updateBal, hNeTkr, hNeOwn]
    · simp [updateBal, hNeTkr]

/--
  **CPI Spec 2 (`cpi::sell_nft_trade_pool`)**:
  Invoking `sellNftTradePool` from a state satisfying `PoolInv`:
    1. Preserves `PoolInv` (including `GlobalVaultSolvency`);
    2. Increments `nftsHeld` and `takerSellCount` by 1, decrements `priceOffset` by 1;
    3. Debits `taker` by 1 NFT;
    4. **Frame Condition**: leaves every unrelated account `u ≠ taker` untouched.
-/
theorem cpi_sellNftTradePool_spec
    {s s' : TensorAmmState} {taker u : Pubkey} {minPrice creatorsFee : Nat}
    (hInv   : PoolInv s)
    (hNeTkr : u ≠ taker)
    (hOk    : stepTaker s (.sellNftTradePool taker minPrice creatorsFee) = .ok s') :
    PoolInv s' ∧
    s'.nftsHeld = s.nftsHeld + 1 ∧
    s'.priceOffset = s.priceOffset - 1 ∧
    s'.takerSellCount = s.takerSellCount + 1 ∧
    s'.userNfts taker = s.userNfts taker - 1 ∧
    s'.userSol u = s.userSol u ∧
    s'.userNfts u = s.userNfts u := by
  have hInv' := stepTaker_preserves_inv hInv hOk
  simp only [stepTaker] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  cases hP : currentPrice s.config s.priceOffset .sell with
  | error e => simp [hP] at hOk
  | ok price =>
    simp only [hP] at hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
    simp only [Except.ok.injEq] at hOk; subst hOk
    refine ⟨hInv', rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [updateBal]
    · simp [updateBal, hNeTkr]
    · simp [updateBal, hNeTkr]

/--
  **CPI Spec 3 (`cpi::withdraw_sol`)**:
  Invoking `withdrawSol` from a state satisfying `PoolInv` (valid even when expired):
    1. Preserves `PoolInv`;
    2. Decrements `poolLamports` and `poolAmount` by exact `lamports`;
    3. Credits `OWNER_PK` by exact `lamports`;
    4. **Frame Condition**: leaves every unrelated user `u ≠ OWNER_PK` untouched.
-/
theorem cpi_withdrawSol_spec
    {s s' : TensorAmmState} {u : Pubkey} {lamports : Nat}
    (hInv   : PoolInv s)
    (hNeOwn : u ≠ OWNER_PK)
    (hOk    : stepOwner s (.withdrawSol lamports) = .ok s') :
    PoolInv s' ∧
    s'.poolLamports = s.poolLamports - lamports ∧
    s'.poolAmount = s.poolAmount - lamports ∧
    s'.userSol OWNER_PK = s.userSol OWNER_PK + lamports ∧
    s'.userSol u = s.userSol u := by
  have hInv' := stepOwner_preserves_inv hInv hOk
  simp only [stepOwner] at hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk; have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  have ⟨_, hOk⟩ := ite_err_eq_ok hOk
  simp only [Except.ok.injEq] at hOk; subst hOk
  refine ⟨hInv', rfl, rfl, ?_, ?_⟩
  · simp [updateBal]
  · simp [updateBal, hNeOwn]

/-! ### Token-2022 Risk Tier Classification (`TokenRiskProfile`) -/

/--
  Tensor AMM's `t22/*` instructions (`instructions/t22/*.rs`) bind `Program<'info, Token2022>`
  and call `tensor_toolbox::token_2022::validate_mint` (`shared_accounts.rs:626`), which
  rejects `TransferFee`, `PermanentDelegate`, `NonTransferable`, and arbitrary unapproved
  transfer hooks, while `legacy/*` validates Metaplex MasterEdition/Edition NFTs.
  Pool currency is strictly native SOL (`create_pool.rs:100`, `currency = Pubkey::default()`).
  Therefore, any mint accepted by Tensor AMM without transfer hooks / fees / permanent delegate
  belongs to `isSafeMint`.
-/
def tensorAmmAcceptsMint (m : Mint) : Bool :=
  let p := classifyMint m
  !p.hasTransferFee && !p.hasTransferHook && !p.hasPermanentDelegate && !p.isNonTransferable

theorem tensorAmm_acceptedMint_isSafe (m : Mint) (hAcc : tensorAmmAcceptsMint m = true) :
    isSafeMint m := by
  unfold tensorAmmAcceptsMint at hAcc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAcc
  exact cleanProfile_implies_isSafeMint m hAcc.1.1.1 hAcc.1.1.2 hAcc.1.2 hAcc.2

theorem tensorAmm_rejects_transferFee_and_permanentDelegate (m : Mint)
    (hT22 : m.programKind = .token2022)
    (hRisk : m.extensions.transferFee.isSome = true ∨ m.extensions.permanentDelegate.isSome = true) :
    tensorAmmAcceptsMint m = false := by
  unfold tensorAmmAcceptsMint classifyMint
  rcases hRisk with h | h <;> simp [hT22, h]

end Solana.Protocols.TensorAmm.CpiSpec
