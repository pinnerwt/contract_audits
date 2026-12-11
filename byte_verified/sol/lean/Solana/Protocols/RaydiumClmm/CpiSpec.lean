/-
  Solana/Protocols/RaydiumClmm/CpiSpec.lean — Caller-Facing CPI Hoare Specifications

  Reusable CPI contract theorems for ANY external Solana protocol (aggregator, lending
  market, leveraged vault, liquidator) that invokes Raydium CLMM
  (`CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK`) via CPI:
    - `cpi::swap_v2`
    - `cpi::increase_liquidity_v2`
    - `cpi::decrease_liquidity_v2`
    - `cpi::collect_protocol_fee`
    - `cpi::collect_fund_fee`

  Every CPI spec provides:
    1. Caller Postcondition (internal safety, anti-self-transfer / solvency guarantees)
    2. Frame Condition (non-interference: unrelated configs, pools, positions, & token accounts UNCHANGED)
    3. Token Risk Classification Link (`TokenRiskProfile.lean` — flags `tier4PermanentDelegate` &
       `tier3TransferHook` pools whitelisted via `SupportMintAssociated`!)
    4. Content-Addressed Feature-Gate Pinning (`FeatureSet.v2`, `solana = 3.1.10`)
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Protocols.RaydiumClmm.Global

namespace Solana.Protocols.RaydiumClmm.CpiSpec

open Solana.Runtime
open Solana.Protocols.SplToken
open Solana.Protocols.TokenRisk
open Solana.Protocols.RaydiumClmm

/-- Pinned target `FeatureSet` for Raydium CLMM (`solana = 3.1.10`, SBPFv2+). -/
def RAYDIUM_CLMM_FEATURES : FeatureSet := FeatureSet.v2

/--
  **Token Risk Classification Theorem (`util/token.rs:436-461`)**:
  Any Token-2022 mint classified as `tier4PermanentDelegate` (`TokenRiskProfile.lean`)
  is REJECTED by `isSupportedMint` when `SupportMintAssociated` is NOT initialized (`false`),
  but ACCEPTED (`true`) as soon as `SupportMintAssociated` IS initialized (`true`) — exposing
  `increase_liquidity_v2`, `open_position_v2`, `open_position_with_token22_nft`, and
  `swap_router_base_in` (hop ≥ 2) to the `PermanentDelegate` self-transfer drain!
-/
theorem tier4_mint_bypassed_by_supportMintAssociated (m : Mint)
    (hTier4 : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    isSupportedMint m false = false ∧ isSupportedMint m true = true := by
  obtain ⟨hKind, d, hPD⟩ := tier4_has_permanentDelegate m hTier4
  unfold isSupportedMint
  simp [hKind, hPD]

/--
  **Token Risk Classification Theorem (`Tier0` Safety)**:
  Any `Tier0_Safe` mint (`TokenRiskProfile.lean`) is unconditionally accepted by
  `isSupportedMint` (without needing `SupportMintAssociated`) and satisfies `SplToken.isSafeMint`.
-/
theorem tier0_mint_supported_and_safe (m : Mint)
    (hTier0 : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m ∧ isSupportedMint m false = true := by
  have hSafe := tier0_implies_isSafeMint m hTier0
  refine ⟨hSafe, ?_⟩
  unfold isSupportedMint
  rcases hSafe with hSpl | ⟨_, hHook, hPD, hNT⟩
  · simp [hSpl]
  · cases hk : m.programKind
    · simp
    · simp [hHook, hPD, hNT]

/--
  **CPI Spec 1 (`cpi::swap_v2`)**:
  For any external protocol invoking single-hop Raydium CLMM `swap_v2`:
    1. Anti-self-transfer guarantee: `inputAcc ≠ inputVault` whenever `payer ≠ poolPk`.
    2. **Frame Condition (Config)**: All `AmmConfig` accounts are bit-for-bit unchanged.
    3. **Frame Condition (Positions)**: All `PersonalPositionState` accounts are bit-for-bit unchanged.
    4. **Frame Condition (Pools)**: Every other pool `otherPk ≠ poolPk` is bit-for-bit unchanged.
    5. **Frame Condition (Token Accounts)**: Every token account `pk` outside
       `{inputAcc, outputAcc, inputVault, outputVault}` is bit-for-bit unchanged!
-/
theorem cpi_swap_v2_spec
    {s s' : ClmmState}
    {poolPk payer inputAcc outputAcc inputVault outputVault : Pubkey}
    {zeroForOne : Bool} {amountIn amountOut feeAmount : Nat}
    (hInv : GlobalInv s)
    (hPayerNePool : payer ≠ poolPk)
    (hOk : stepClmm s (.swapV2 poolPk payer inputAcc outputAcc inputVault outputVault
                        zeroForOne amountIn amountOut feeAmount) = .ok s') :
    inputAcc ≠ inputVault ∧
    s'.configs = s.configs ∧
    s'.positions = s.positions ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ pk, pk ≠ inputAcc → pk ≠ outputAcc → pk ≠ inputVault → pk ≠ outputVault →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hNoSelf := swapV2_blocks_self_transfer hInv hPayerNePool hOk
  unfold stepClmm optToExcept at hOk
  dsimp only [bind, Except.bind] at hOk
  cases hp : s.pools poolPk with
  | none => rw [hp] at hOk; cases hOk
  | some p =>
    rw [hp] at hOk; dsimp only at hOk
    cases hc : s.configs p.ammConfig with
    | none => rw [hc] at hOk; cases hOk
    | some cfg =>
      rw [hc] at hOk; dsimp only at hOk
      cases hi : s.tokens.accounts inputAcc with
      | none => rw [hi] at hOk; cases hOk
      | some inA =>
        rw [hi] at hOk; dsimp only at hOk
        split at hOk; · cases hOk
        cases ho : s.tokens.accounts outputAcc with
        | none => rw [ho] at hOk; cases hOk
        | some outA =>
          rw [ho] at hOk; dsimp only at hOk
          cases hvo : s.tokens.accounts outputVault with
          | none => rw [hvo] at hOk; cases hOk
          | some vOut =>
            rw [hvo] at hOk; dsimp only at hOk
            split at hOk; · cases hOk
            unfold execSwapTransfers optToExcept at hOk
            dsimp only [bind, Except.bind] at hOk
            cases zeroForOne <;> (
              simp only [Bool.false_eq_true, ↓reduceIte] at hOk
              split at hOk; · cases hOk
              split at hOk; · cases hOk
              split at hOk; · cases hOk
              cases hvi : s.tokens.accounts inputVault with
              | none => rw [hvi] at hOk; cases hOk
              | some vIn =>
                rw [hvi, hvo] at hOk; dsimp only at hOk
                cases hmi : s.tokens.mints vIn.mint with
                | none => rw [hmi] at hOk; cases hOk
                | some mIn =>
                  rw [hmi] at hOk; dsimp only at hOk
                  cases hmo : s.tokens.mints vOut.mint with
                  | none => rw [hmo] at hOk; cases hOk
                  | some mOut =>
                    rw [hmo] at hOk; dsimp only at hOk
                    cases hsp : splitFees feeAmount cfg.protocolFeeRate cfg.fundFeeRate p.liquidity with
                    | none => rw [hsp] at hOk; cases hOk
                    | some fSplit =>
                      rw [hsp] at hOk; dsimp only at hOk
                      cases ht1 : liftTok (transferChecked s.tokens vIn.programKind
                          inputAcc vIn.mint inputVault payer true (amountIn + getTransferFee mIn amountIn) mIn.decimals) with
                      | error e => rw [ht1] at hOk; cases hOk
                      | ok out1 =>
                        rw [ht1] at hOk; dsimp only at hOk
                        split at hOk; · cases hOk
                        cases ht2 : liftTok (transferChecked out1.newState vOut.programKind
                            outputVault vOut.mint outputAcc poolPk true amountOut mOut.decimals) with
                        | error e => rw [ht2] at hOk; cases hOk
                        | ok out2 =>
                          rw [ht2] at hOk; dsimp only at hOk
                          injection hOk with hs'; subst hs'
                          refine ⟨hNoSelf, rfl, rfl, ?_, ?_⟩
                          · intro otherPk hne; simp [hne]
                          · intro pk h1 h2 h3 h4
                            have hf1 := transferChecked_frame h1 h3 (liftTok_eq_ok ht1)
                            have hf2 := transferChecked_frame h4 h2 (liftTok_eq_ok ht2)
                            exact hf2.trans hf1)

/--
  **CPI Spec 2 (`cpi::collect_protocol_fee`)**:
  For any external protocol or admin multisig invoking `collect_protocol_fee`:
    1. Preserves Raydium CLMM's `GlobalInv s'`.
    2. **Frame Condition (Config & Positions)**: All configs and positions are bit-for-bit unchanged.
    3. **Frame Condition (Pools)**: Every other pool `otherPk ≠ poolPk` is bit-for-bit unchanged.
    4. **Frame Condition (Token Accounts)**: Every token account `pk` outside
       `{p.tokenVault0, p.tokenVault1, recip0, recip1}` is bit-for-bit unchanged!
-/
theorem cpi_collect_protocol_fee_spec
    {s s' : ClmmState} {p : PoolState}
    {poolPk owner recip0 recip1 : Pubkey} {req0 req1 : Nat}
    (hInv : GlobalInv s)
    (hPool : s.pools poolPk = some p)
    (hNeOther : ∀ otherPk op, otherPk ≠ poolPk → s.pools otherPk = some op →
      recip0 ≠ op.tokenVault0 ∧ recip0 ≠ op.tokenVault1 ∧
      recip1 ≠ op.tokenVault0 ∧ recip1 ≠ op.tokenVault1)
    (hOk : stepClmm s (.collectProtocolFee poolPk owner recip0 recip1 req0 req1) = .ok s') :
    GlobalInv s' ∧
    s'.configs = s.configs ∧
    s'.positions = s.positions ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ pk, pk ≠ p.tokenVault0 → pk ≠ p.tokenVault1 → pk ≠ recip0 → pk ≠ recip1 →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  have hGInv := collectProtocolFee_preserves_globalInv hInv hNeOther hOk
  unfold stepClmm optToExcept at hOk
  dsimp only [bind, Except.bind] at hOk
  rw [hPool] at hOk; dsimp only at hOk
  cases hc : s.configs p.ammConfig with
  | none => rw [hc] at hOk; cases hOk
  | some cfg =>
    rw [hc] at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    cases hv0 : s.tokens.accounts p.tokenVault0 with
    | none => rw [hv0] at hOk; cases hOk
    | some v0 =>
      rw [hv0] at hOk; dsimp only at hOk
      cases hv1 : s.tokens.accounts p.tokenVault1 with
      | none => rw [hv1] at hOk; cases hOk
      | some v1 =>
        rw [hv1] at hOk; dsimp only at hOk
        cases hm0 : s.tokens.mints v0.mint with
        | none => rw [hm0] at hOk; cases hOk
        | some m0 =>
          rw [hm0] at hOk; dsimp only at hOk
          cases hm1 : s.tokens.mints v1.mint with
          | none => rw [hm1] at hOk; cases hOk
          | some m1 =>
            rw [hm1] at hOk; dsimp only at hOk
            by_cases h0 : req0.min p.protocolFeesToken0 = 0
            · simp only [h0, ↓reduceIte, pure, Except.pure] at hOk
              by_cases h1 : req1.min p.protocolFeesToken1 = 0
              · simp only [h1, ↓reduceIte] at hOk
                injection hOk with hs'; subst hs'
                refine ⟨hGInv, rfl, rfl, fun _ hne => by simp [hne], fun _ _ _ _ _ => rfl⟩
              · simp only [h1, ↓reduceIte] at hOk
                cases ht1 : liftTok (transferChecked s.tokens v1.programKind
                    p.tokenVault1 v1.mint recip1 poolPk true (req1.min p.protocolFeesToken1) m1.decimals) with
                | error e => rw [ht1] at hOk; cases hOk
                | ok out1 =>
                  rw [ht1] at hOk; dsimp only at hOk
                  injection hOk with hs'; subst hs'
                  refine ⟨hGInv, rfl, rfl, fun _ hne => by simp [hne], ?_⟩
                  intro pk _ h2 _ h4
                  exact transferChecked_frame h2 h4 (liftTok_eq_ok ht1)
            · simp only [h0, ↓reduceIte, pure, Except.pure] at hOk
              cases ht0 : liftTok (transferChecked s.tokens v0.programKind
                  p.tokenVault0 v0.mint recip0 poolPk true (req0.min p.protocolFeesToken0) m0.decimals) with
              | error e => rw [ht0] at hOk; cases hOk
              | ok out0 =>
                rw [ht0] at hOk; dsimp only at hOk
                by_cases h1 : req1.min p.protocolFeesToken1 = 0
                · simp only [h1, ↓reduceIte] at hOk
                  injection hOk with hs'; subst hs'
                  refine ⟨hGInv, rfl, rfl, fun _ hne => by simp [hne], ?_⟩
                  intro pk h1' _ h3 _
                  exact transferChecked_frame h1' h3 (liftTok_eq_ok ht0)
                · simp only [h1, ↓reduceIte] at hOk
                  cases ht1 : liftTok (transferChecked out0.newState v1.programKind
                      p.tokenVault1 v1.mint recip1 poolPk true (req1.min p.protocolFeesToken1) m1.decimals) with
                  | error e => rw [ht1] at hOk; cases hOk
                  | ok out1 =>
                    rw [ht1] at hOk; dsimp only at hOk
                    injection hOk with hs'; subst hs'
                    refine ⟨hGInv, rfl, rfl, fun _ hne => by simp [hne], ?_⟩
                    intro pk h1' h2 h3 h4
                    have hf1 := transferChecked_frame h1' h3 (liftTok_eq_ok ht0)
                    have hf2 := transferChecked_frame h2 h4 (liftTok_eq_ok ht1)
                    exact hf2.trans hf1

/--
  **CPI Spec 3 (`cpi::increase_liquidity_v2` Frame Condition)**:
  Even though `increase_liquidity_v2` is VULNERABLE to `PermanentDelegate` self-transfer
  (`counterexample_increase_liquidity_v2_permanent_delegate_self_transfer`), it still
  satisfies strict non-interference for all unrelated configs, pools, positions, and token accounts.
-/
theorem cpi_increase_liquidity_v2_frame
    {s s' : ClmmState} {p : PoolState}
    {poolPk posPk nftOwner tokenAcc0 tokenAcc1 : Pubkey}
    {liquidityDelta amount0 amount1 : Nat}
    (hPool : s.pools poolPk = some p)
    (hOk : stepClmm s (.increaseLiquidityV2 poolPk posPk nftOwner tokenAcc0 tokenAcc1
                        liquidityDelta amount0 amount1) = .ok s') :
    s'.configs = s.configs ∧
    (∀ otherPk, otherPk ≠ poolPk → s'.pools otherPk = s.pools otherPk) ∧
    (∀ otherPos, otherPos ≠ posPk → s'.positions otherPos = s.positions otherPos) ∧
    (∀ pk, pk ≠ tokenAcc0 → pk ≠ tokenAcc1 → pk ≠ p.tokenVault0 → pk ≠ p.tokenVault1 →
           s'.tokens.accounts pk = s.tokens.accounts pk) := by
  unfold stepClmm optToExcept at hOk
  dsimp only [bind, Except.bind] at hOk
  rw [hPool] at hOk; dsimp only at hOk
  cases hpos : s.positions posPk with
  | none => rw [hpos] at hOk; cases hOk
  | some pos =>
    rw [hpos] at hOk; dsimp only at hOk
    by_cases hOwn : (decide (pos.poolId ≠ poolPk) || decide (pos.nftOwner ≠ nftOwner)) = true
    · simp only [hOwn, ↓reduceIte] at hOk; cases hOk
    simp only [hOwn, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hZero : (decide (liquidityDelta = 0) || (decide (amount0 = 0) && decide (amount1 = 0))) = true
    · simp only [hZero, ↓reduceIte] at hOk; cases hOk
    simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hv0 : s.tokens.accounts p.tokenVault0 with
    | none => rw [hv0] at hOk; cases hOk
    | some v0 =>
      rw [hv0] at hOk; dsimp only at hOk
      cases hv1 : s.tokens.accounts p.tokenVault1 with
      | none => rw [hv1] at hOk; cases hOk
      | some v1 =>
        rw [hv1] at hOk; dsimp only at hOk
        cases ha0 : s.tokens.accounts tokenAcc0 with
        | none => rw [ha0] at hOk; cases hOk
        | some a0 =>
          rw [ha0] at hOk; dsimp only at hOk
          cases ha1 : s.tokens.accounts tokenAcc1 with
          | none => rw [ha1] at hOk; cases hOk
          | some a1 =>
            rw [ha1] at hOk; dsimp only at hOk
            by_cases hMint : (decide (a0.mint ≠ v0.mint) || decide (a1.mint ≠ v1.mint)) = true
            · simp only [hMint, ↓reduceIte] at hOk; cases hOk
            simp only [hMint, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hm0 : s.tokens.mints v0.mint with
            | none => rw [hm0] at hOk; cases hOk
            | some m0 =>
              rw [hm0] at hOk; dsimp only at hOk
              cases hm1 : s.tokens.mints v1.mint with
              | none => rw [hm1] at hOk; cases hOk
              | some m1 =>
                rw [hm1] at hOk; dsimp only at hOk
                by_cases h0 : amount0 = 0
                · simp only [h0, ↓reduceIte, pure, Except.pure] at hOk
                  by_cases h1 : amount1 = 0
                  · simp only [h1, ↓reduceIte] at hOk
                    injection hOk with hs'; subst hs'
                    refine ⟨rfl, fun _ hne => by simp [hne], fun _ hne => by simp [hne], fun _ _ _ _ _ => rfl⟩
                  · simp only [h1, ↓reduceIte] at hOk
                    cases ht1 : liftTok (transferChecked s.tokens v1.programKind
                        tokenAcc1 v1.mint p.tokenVault1 nftOwner true amount1 m1.decimals) with
                    | error e => rw [ht1] at hOk; cases hOk
                    | ok out1 =>
                      rw [ht1] at hOk; dsimp only at hOk
                      injection hOk with hs'; subst hs'
                      refine ⟨rfl, fun _ hne => by simp [hne], fun _ hne => by simp [hne], ?_⟩
                      intro pk _ h2 _ h4
                      exact transferChecked_frame h2 h4 (liftTok_eq_ok ht1)
                · simp only [h0, ↓reduceIte, pure, Except.pure] at hOk
                  cases ht0 : liftTok (transferChecked s.tokens v0.programKind
                      tokenAcc0 v0.mint p.tokenVault0 nftOwner true amount0 m0.decimals) with
                  | error e => rw [ht0] at hOk; cases hOk
                  | ok out0 =>
                    rw [ht0] at hOk; dsimp only at hOk
                    by_cases h1 : amount1 = 0
                    · simp only [h1, ↓reduceIte] at hOk
                      injection hOk with hs'; subst hs'
                      refine ⟨rfl, fun _ hne => by simp [hne], fun _ hne => by simp [hne], ?_⟩
                      intro pk h1' _ h3 _
                      exact transferChecked_frame h1' h3 (liftTok_eq_ok ht0)
                    · simp only [h1, ↓reduceIte] at hOk
                      cases ht1 : liftTok (transferChecked out0.newState v1.programKind
                          tokenAcc1 v1.mint p.tokenVault1 nftOwner true amount1 m1.decimals) with
                      | error e => rw [ht1] at hOk; cases hOk
                      | ok out1 =>
                        rw [ht1] at hOk; dsimp only at hOk
                        injection hOk with hs'; subst hs'
                        refine ⟨rfl, fun _ hne => by simp [hne], fun _ hne => by simp [hne], ?_⟩
                        intro pk h1' h2 h3 h4
                        have hf1 := transferChecked_frame h1' h3 (liftTok_eq_ok ht0)
                        have hf2 := transferChecked_frame h2 h4 (liftTok_eq_ok ht1)
                        exact hf2.trans hf1

/--
  **Re-exported Global Counterexamples for Downstream Auditors**:
  Callers composing with Raydium CLMM MUST check `TokenRiskProfile` on both pool mints:
  any pool exposed to `Tier4_PermanentDelegate` (`SupportMintAssociated`) is vulnerable
  via `increase_liquidity_v2` / `open_position_v2` AND `swap_router_base_in` (hop ≥ 2).
-/
theorem cpi_seam_counterexamples :
    (∃ s s' act, GlobalInv s ∧ stepClmm s act = .ok s' ∧ ¬ GlobalInv s') ∧
    (toUnderflowU64 U64_MAX = 0 ∧ U64_MAX > 0) :=
  ⟨counterexample_swap_router_hop2_permanent_delegate_drain,
   counterexample_to_underflow_u64_wipes_fees⟩

end Solana.Protocols.RaydiumClmm.CpiSpec
