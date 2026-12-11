/-
  Evm/Ecosystem/CrossProtocolTop85.lean — Cross-Protocol First-Principles Analysis (DefiLlama Top 85 EVM)

  Extends `CrossProtocol.lean` (Chains 1–4), `CrossProtocolTop25.lean` (Chains 5–8),
  `CrossProtocolTop45.lean` (Chains 9–12), and `CrossProtocolTop65.lean` (Chains 13–16)
  across ALL 85 EVM DeFi & Core Infrastructure protocols under `Evm.Ecosystem.FirstPrinciples`
  (Law I: NoRiskFreeExtraction, Law II: GlobalVaultSolvency, Law III: VaultLiveness):

    - **Chain 17 (Law I & II — Universal Account/Approval/Hook Infrastructure Seams)**:
      Permit2 (`type(uint160).max` sentinel never decrements), ERC-4337 EntryPoint (`postOp`
      revert + unused-gas penalty drains `paymasterDeposit`), and Uniswap V4 (`Hooks.sol`
      `BEFORE_SWAP_RETURNS_DELTA_FLAG` diverts swap input into hook ERC-6909 claims).

    - **Chain 18 (Law I & II — Empty-Vault Exchange-Rate Inflation & Rebasing Contagion)**:
      Resupply (`ResupplyPairCore.sol:578` empty ERC-4626 collateral vault donation collapses
      `rawExchangeRate = 0` → `10M` unbacked `reUSD`), Harvest Finance (zero virtual shares
      → victim gets `0` shares), Origin `OETH`/`OUSD` (rebasing credits 1-wei short-delivery),
      and Sablier V2 (missing balance-delta check on FoT + pre-cliff cancellation).

    - **Chain 19 (Law II & III — Optimistic Bridge & Oracle-Free / Uncollateralized Credit Cascades)**:
      Across (undisputed malicious root bundle drains `SpokePool`), Frankencoin (`coverLoss`
      wipes FPS equity & mints deficit ZCHF), Reserve Protocol (wipes `StRSR` + haircuts
      `RToken`), and Wildcat (uncollateralized borrower delinquency permanently blocks exit).

    - **Chain 20 (Law II & III — Leveraged / Isolated / Fixed-Rate Lending & LRT Rate-Limiter)**:
      Gearbox V3 (bad-debt socialization cuts Diesel LP shares `1000 → 630`), Silo V2 (bad
      debt dilutes borrowable collateral lenders by 50% while `protectedAssets` stay 100%
      isolated), Exactly (fixed-maturity backup utilization + bad-debt illiquidity), and
      Puffer (`dailyWithdrawalLimit` + validator slashing + exit fee).
-/

import Evm.Ecosystem.CrossProtocolTop65
import Evm.Protocols.UniswapV4.Global
import Evm.Protocols.UniswapV4.CallSpec
import Evm.Protocols.Frankencoin.Global
import Evm.Protocols.Frankencoin.CallSpec
import Evm.Protocols.ReserveProtocol.Global
import Evm.Protocols.ReserveProtocol.CallSpec
import Evm.Protocols.Resupply.Global
import Evm.Protocols.Resupply.CallSpec
import Evm.Protocols.GearboxV3.Global
import Evm.Protocols.GearboxV3.CallSpec
import Evm.Protocols.Across.Global
import Evm.Protocols.Across.CallSpec
import Evm.Protocols.Wildcat.Global
import Evm.Protocols.Wildcat.CallSpec
import Evm.Protocols.Aura.Global
import Evm.Protocols.Aura.CallSpec
import Evm.Protocols.Permit2.Global
import Evm.Protocols.Permit2.CallSpec
import Evm.Protocols.GnosisSafe.Global
import Evm.Protocols.GnosisSafe.CallSpec
import Evm.Protocols.Erc4337.Global
import Evm.Protocols.Erc4337.CallSpec
import Evm.Protocols.Puffer.Global
import Evm.Protocols.Puffer.CallSpec
import Evm.Protocols.OriginProtocol.Global
import Evm.Protocols.OriginProtocol.CallSpec
import Evm.Protocols.Alchemix.Global
import Evm.Protocols.Alchemix.CallSpec
import Evm.Protocols.SiloV2.Global
import Evm.Protocols.SiloV2.CallSpec
import Evm.Protocols.SablierV2.Global
import Evm.Protocols.SablierV2.CallSpec
import Evm.Protocols.Tokemak.Global
import Evm.Protocols.Tokemak.CallSpec
import Evm.Protocols.Superform.Global
import Evm.Protocols.Superform.CallSpec
import Evm.Protocols.Exactly.Global
import Evm.Protocols.Exactly.CallSpec
import Evm.Protocols.Harvest.Global
import Evm.Protocols.Harvest.CallSpec

namespace Evm.Ecosystem.CrossProtocolTop85

open Evm.Vm
open Evm.Runtime

/--
  **Cross-Protocol Chain 17 (Law I & II — Universal Account, Approval & Hook Infrastructure Seams)**:
  Combines Permit2 infinite-allowance drain, ERC-4337 EntryPoint paymaster deposit drain,
  and Uniswap V4 `beforeSwapReturnDelta` hook value diversion.
-/
theorem chain17_account_approval_and_hook_infrastructure_seams :
    -- (1) Permit2 UINT160_MAX sentinel never decrements -> full owner balance drained
    (∃ (s₀ s1 s2 s3 s4 : Evm.Protocols.Permit2.Permit2World),
      Evm.Protocols.Permit2.GlobalInv s₀ ∧ Evm.Protocols.Permit2.GlobalInv s3 ∧
      Evm.Protocols.Permit2.stepAllowanceTransfer s₀ (.approve Evm.Protocols.Permit2.UINT160_MAX 0) = .ok s1 ∧
      s1.packedExpiration = s1.blockTimestamp ∧
      Evm.Protocols.Permit2.stepAllowanceTransfer s1 (.transferFrom 600) = .ok s2 ∧
      s2.packedAmount = Evm.Protocols.Permit2.UINT160_MAX ∧
      Evm.Protocols.Permit2.stepAllowanceTransfer s2 (.transferFrom 400) = .ok s3 ∧
      s3.ownerBal = 0 ∧ s3.spenderBal = 1000 ∧ s3.packedAmount = Evm.Protocols.Permit2.UINT160_MAX ∧
      Reachable (compose2 (· = s₀) Evm.Protocols.Permit2.stepSignatureTransfer
        Evm.Protocols.Permit2.stepAllowanceTransfer) s3 ∧
      Evm.Protocols.Permit2.stepAllowanceTransfer s3 (.advanceTime 1) = .ok s4 ∧
      Evm.Protocols.Permit2.stepAllowanceTransfer s4 (.transferFrom 1) = .error (.Revert "AllowanceExpired")) ∧
    -- (2) ERC-4337 EntryPoint postOp revert + unused-gas penalty drains paymasterDeposit
    (∃ s1,
      Evm.Protocols.Erc4337.stepHandleOp Evm.Protocols.Erc4337.witnessEntryPointState
        (.handlePaymasterOp 0 1_000_000 100_000 50_000 5_000_000 0 2_000_000 2 true) = .ok s1 ∧
      Evm.Protocols.Erc4337.Erc4337GlobalInv s1 ∧ s1.paymasterDeposit = 0 ∧
      s1.paymasterDeposit < Evm.Protocols.Erc4337.witnessEntryPointState.paymasterDeposit ∧
      s1.accountDeposit = Evm.Protocols.Erc4337.witnessEntryPointState.accountDeposit ∧
      s1.beneficiaryBal = 1_000_000 ∧ s1.accountNonce = 1) ∧
    -- (3) Uniswap V4 hook beforeSwapReturnDelta diverts 1000 input into ERC-6909 claims
    (∃ (s0 s1 s2 s3 s4 s5 : Evm.Protocols.UniswapV4.UniV4World),
      Evm.Protocols.UniswapV4.initUniV4 s0 ∧ s0.hookReturnsDelta = true ∧
      Evm.Protocols.UniswapV4.stepUnlock s0 .enterUnlock = .ok s1 ∧
      Evm.Protocols.UniswapV4.stepHookLiquidity s1 (.swap true 1000 0 1000) = .ok s2 ∧
      Evm.Protocols.UniswapV4.stepUnlock s2 .exitUnlock = .error (.Revert "CurrencyNotSettled") ∧
      Evm.Protocols.UniswapV4.stepUnlock s2 (.syncSettle true false 1000) = .ok s3 ∧
      Evm.Protocols.UniswapV4.stepUnlock s3 (.mint true true (addr 0xBAD) 1000) = .ok s4 ∧
      Evm.Protocols.UniswapV4.stepUnlock s4 .exitUnlock = .ok s5 ∧
      s5.unlocked = false ∧ s5.claims0 (addr 0xBAD) = 1000 ∧ s5.erc6909Claims0 = 1000) :=
  ⟨Evm.Protocols.Permit2.permit2_cross_protocol_seam,
   Evm.Protocols.Erc4337.erc4337_cross_protocol_seam,
   Evm.Protocols.UniswapV4.univ4_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 18 (Law I & II — Empty-Vault Inflation & Rebasing Contagion)**:
  Resupply empty ERC-4626 collateral vault rate collapse (`rawExchangeRate = 0` → `10M` unbacked
  `reUSD`), Harvest Finance 0-share donation inflation, Origin `OETH` rebasing short-delivery,
  and Sablier V2 FoT shortfall.
-/
theorem chain18_empty_vault_inflation_and_rebasing_contagion :
    -- (1) Resupply empty-vault donation collapses rawExchangeRate = 0 -> 10M unbacked reUSD
    (∃ (s₀ s1 s2 s3 : Evm.Protocols.Resupply.ResupplyWorld) (attacker : Address),
      Evm.Protocols.Resupply.GlobalInv s₀ ∧ Evm.Protocols.Resupply.GlobalInv s3 ∧
      Evm.Protocols.Resupply.stepBorrow s₀ (.addCollateralVault attacker 1) = .ok s1 ∧
      Evm.Protocols.Resupply.stepBorrow s1 (.donateToVault (2 * Evm.Protocols.Resupply.EXCHANGE_PRECISION)) = .ok s2 ∧
      Evm.Protocols.Resupply.rawExchangeRate s2.collateralVaultAssets s2.collateralVaultShares = 0 ∧
      Evm.Protocols.Resupply.stepBorrow s2 (.borrow attacker (10000000 * Evm.Protocols.Resupply.EXCHANGE_PRECISION)) = .ok s3 ∧
      Reachable (compose2 (· = s₀) Evm.Protocols.Resupply.stepBorrow Evm.Protocols.Resupply.stepLiquidate) s3 ∧
      s3.userCollateral attacker = 1 ∧
      s3.userReusd attacker = 10000000 * Evm.Protocols.Resupply.EXCHANGE_PRECISION ∧
      s3.userReusd attacker > s3.collateralVaultAssets) ∧
    -- (2) Harvest Finance empty-vault donation inflation rounds Alice to 0 shares
    (∃ s1 s2 s3,
      Evm.Protocols.Harvest.HarvestGlobalInv Evm.Protocols.Harvest.initEmptyHarvestWorld ∧
      Evm.Protocols.Harvest.stepUser Evm.Protocols.Harvest.initEmptyHarvestWorld (.deposit .attacker 1) = .ok s1 ∧
      Evm.Protocols.Harvest.stepUser s1 (.donate 2000) = .ok s2 ∧
      Evm.Protocols.Harvest.getPricePerFullShare s2 = 2001 * Evm.Protocols.Harvest.UNDERLYING_UNIT ∧
      Evm.Protocols.Harvest.stepUser s2 (.deposit .alice 1000) = .ok s3 ∧
      Evm.Protocols.Harvest.HarvestGlobalInv s3 ∧
      s3.userShares .alice = 0 ∧ s3.vaultBal = 3001 ∧ s3.totalSupply = 1) ∧
    -- (3) Origin OETH/OUSD rebasing credit rounding short-delivers 99 < 100 to pool
    (∃ s1 s2 s3,
      Evm.Protocols.OriginProtocol.OriginGlobalInv Evm.Protocols.OriginProtocol.initOriginWorld ∧
      Evm.Protocols.OriginProtocol.stepRebase Evm.Protocols.OriginProtocol.initOriginWorld (.accrueYield 3) = .ok s1 ∧
      Evm.Protocols.OriginProtocol.stepRebase s1 (.rebase 3) = .ok s2 ∧
      Evm.Protocols.OriginProtocol.balanceOf s2 .alice = 1002 ∧ s2.totalSupply = 1003 ∧
      Evm.Protocols.OriginProtocol.stepUser s2 (.transfer .alice .pool 100) = .ok s3 ∧
      Evm.Protocols.OriginProtocol.OriginGlobalInv s3 ∧
      Evm.Protocols.OriginProtocol.balanceOf s3 .pool = 99 ∧
      Evm.Protocols.OriginProtocol.balanceOf s3 .pool < 100) ∧
    -- (4) Sablier V2 FoT short-delivery breaks maturity withdrawal
    (∃ s1 s2,
      Evm.Protocols.SablierV2.stepStream Evm.Protocols.SablierV2.witnessFotInit
        (.createWithDurations 1000 0 100 false) = .ok s1 ∧
      s1.actualPoolBal < Evm.Protocols.SablierV2.remainingStream s1 ∧
      Evm.Protocols.SablierV2.stepCancelTime s1 (.advanceTime 100) = .ok s2 ∧
      Evm.Protocols.SablierV2.withdrawableAmountOf s2 = 1000 ∧
      Evm.Protocols.SablierV2.stepStream s2 (.withdraw 1000) = .error .InsufficientBalance) :=
  ⟨Evm.Protocols.Resupply.resupply_cross_protocol_seam,
   Evm.Protocols.Harvest.harvest_cross_protocol_seam,
   Evm.Protocols.OriginProtocol.origin_cross_protocol_seam,
   Evm.Protocols.SablierV2.sablier_cross_protocol_seam.1⟩

/--
  **Cross-Protocol Chain 19 (Law II & III — Optimistic Bridge & Credit/CDP Loss Cascades)**:
  Across undisputed malicious root bundle drain, Frankencoin `coverLoss` equity wipeout,
  Reserve Protocol StRSR wipeout + RToken haircut, and Wildcat borrower delinquency freeze.
-/
theorem chain19_optimistic_bridge_and_credit_loss_cascades :
    -- (1) Across undisputed malicious root bundle drains SpokePool with 0 relays filled
    (∃ (s₀ s1 s2 s3 s4 : Evm.Protocols.Across.AcrossWorld) (attacker disputer : Address),
      Evm.Protocols.Across.GlobalInv s₀ ∧ Evm.Protocols.Across.GlobalInv s4 ∧
      (∀ id, s₀.filledRelays id = false) ∧
      Evm.Protocols.Across.stepRootBundle s₀ (.proposeRootBundle attacker) = .ok s1 ∧
      Evm.Protocols.Across.stepRootBundle s1 (.advanceTime (Evm.Protocols.Across.defaultLiveness + 1)) = .ok s2 ∧
      Evm.Protocols.Across.stepRootBundle s2 (.disputeRootBundle disputer) =
        .error (.Revert "Request passed liveness") ∧
      Evm.Protocols.Across.stepRootBundle s2 .executeRootBundle = .ok s3 ∧
      Evm.Protocols.Across.stepRootBundle s3 (.executeRelayerRefundLeaf attacker 1000) = .ok s4 ∧
      Reachable (compose2 (· = s₀) Evm.Protocols.Across.stepDepositFill Evm.Protocols.Across.stepRootBundle) s4 ∧
      (∀ id, s4.filledRelays id = false) ∧
      s4.spokePoolBal = 0 ∧ s4.totalRefunded = 1000 ∧ s4.userBal attacker = 1000) ∧
    -- (2) Frankencoin challenge shortfall wipes FPS equity and under-backs minterReserve
    (∃ s1 s2,
      Evm.Protocols.Frankencoin.FrankenGlobalInv Evm.Protocols.Frankencoin.initFrankenWorld ∧
      Evm.Protocols.Frankencoin.initFrankenWorld.equity = 20000 * Evm.Protocols.Frankencoin.ONE_DEC18 ∧
      Evm.Protocols.Frankencoin.initFrankenWorld.reserveBalance ≥
        Evm.Protocols.Frankencoin.initFrankenWorld.minterReserve ∧
      Evm.Protocols.Frankencoin.stepChallenge Evm.Protocols.Frankencoin.initFrankenWorld
        (.launchChallenge (100 * Evm.Protocols.Frankencoin.ONE_DEC18)
          (1000 * Evm.Protocols.Frankencoin.ONE_DEC18)) = .ok s1 ∧
      Evm.Protocols.Frankencoin.stepChallenge s1
        (.bid (100 * Evm.Protocols.Frankencoin.ONE_DEC18)
          (500 * Evm.Protocols.Frankencoin.ONE_DEC18)) = .ok s2 ∧
      Evm.Protocols.Frankencoin.FrankenGlobalInv s2 ∧
      s2.equity = 0 ∧ s2.reserveBalance = 0 ∧ s2.reserveBalance < s2.minterReserve) ∧
    -- (3) Reserve Protocol collateral default wipes StRSR and haircuts RToken basket rate
    (∃ s1 s2 s3 s4,
      Evm.Protocols.ReserveProtocol.ReserveGlobalInv Evm.Protocols.ReserveProtocol.initReserveWorld ∧
      Evm.Protocols.ReserveProtocol.stepIssueRedeem Evm.Protocols.ReserveProtocol.initReserveWorld
        (.issue .alice 1000) = .ok s1 ∧
      Evm.Protocols.ReserveProtocol.rTokenBasketRate s1 = Evm.Protocols.ReserveProtocol.FIX_ONE ∧
      Evm.Protocols.ReserveProtocol.stepRebalanceSeize s1 (.collateralDefault 600) = .ok s2 ∧
      Evm.Protocols.ReserveProtocol.stepIssueRedeem s2 (.redeem .alice 100) =
        .error (.Revert "partial redemption; use redeemCustom") ∧
      Evm.Protocols.ReserveProtocol.stepRebalanceSeize s2 (.rebalanceSeizeRSR 1000 300) = .ok s3 ∧
      s3.stRsrBacking = 0 ∧ s3.stRsrShares = 0 ∧ s3.basketBacking = 700 ∧
      Evm.Protocols.ReserveProtocol.stepRebalanceSeize s3 .rebalanceHaircut = .ok s4 ∧
      Evm.Protocols.ReserveProtocol.ReserveGlobalInv s4 ∧
      s4.basketsNeeded = 700 ∧
      Evm.Protocols.ReserveProtocol.rTokenBasketRate s4 < Evm.Protocols.ReserveProtocol.FIX_ONE) ∧
    -- (4) Wildcat uncollateralized borrower delinquency blocks withdrawal permanently
    (∃ s1 s2 s3,
      Evm.Protocols.Wildcat.stepBorrower Evm.Protocols.Wildcat.witnessWildcatState (.borrow 800) = .ok s1 ∧
      Evm.Protocols.Wildcat.WildcatGlobalInv s1 ∧
      Evm.Protocols.Wildcat.stepLender s1 (.queueWithdrawal .alice 600) = .ok s2 ∧
      Evm.Protocols.Wildcat.WildcatGlobalInv s2 ∧
      s2.isDelinquent = true ∧ s2.marketAssets < s2.queuedWithdrawals ∧
      Evm.Protocols.Wildcat.stepLender s2 (.executeWithdrawal 600) = .error (.Revert "NullWithdrawalAmount") ∧
      Evm.Protocols.Wildcat.stepBorrower s2
        (.accrueDelinquency Evm.Protocols.Wildcat.SECONDS_IN_365_DAYS 1_000) = .ok s3 ∧
      Evm.Protocols.Wildcat.WildcatGlobalInv s3 ∧
      s3.isDelinquent = true ∧ s2.scaleFactor < s3.scaleFactor ∧
      s3.marketAssets < s3.queuedWithdrawals ∧
      Evm.Protocols.Wildcat.stepLender s3 (.executeWithdrawal 600) = .error (.Revert "NullWithdrawalAmount")) :=
  ⟨Evm.Protocols.Across.across_cross_protocol_seam,
   Evm.Protocols.Frankencoin.frankencoin_cross_protocol_seam,
   Evm.Protocols.ReserveProtocol.reserve_cross_protocol_seam,
   Evm.Protocols.Wildcat.wildcat_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 20 (Law II & III — Leveraged / Isolated / Fixed-Rate Lending & LRT Limits)**:
  Gearbox V3 bad-debt socialization, Silo V2 isolated bad-debt dilution (proving `protectedAssets`
  isolation!), Exactly fixed-maturity backup illiquidity, and Puffer daily withdrawal limit.
-/
theorem chain20_lending_isolation_and_lrt_limit_seams :
    -- (1) Gearbox V3 credit-account shortfall socializes 370 bad debt to Diesel LPs (1000 -> 630)
    (∃ s5 s6, Reachable Evm.Protocols.GearboxV3.gearboxSystem s5 ∧
      Evm.Protocols.GearboxV3.gearboxSystem.step s5 (.b (.liquidateCreditAccount 9500)) = .ok s6 ∧
      s5.treasuryShares = 50 ∧ Evm.Protocols.GearboxV3.treasuryBuffer s5 = 50 ∧
      Evm.Protocols.GearboxV3.convertToAssets s5 (s5.userDieselShares (addr 0xB0B)) = 1000 ∧
      s6.treasuryShares = 0 ∧
      Evm.Protocols.GearboxV3.convertToAssets s6 (s6.userDieselShares (addr 0xB0B)) = 630 ∧
      Evm.Protocols.GearboxV3.convertToAssets s6 (s6.userDieselShares (addr 0xB0B)) <
        Evm.Protocols.GearboxV3.convertToAssets s5 (s5.userDieselShares (addr 0xB0B))) ∧
    -- (2) Silo V2 bad debt dilutes collateral lenders 50% while protectedAssets stay 100% isolated
    (∃ s1 s2 s3 s4 s5,
      Evm.Protocols.SiloV2.GlobalInv Evm.Protocols.SiloV2.witnessSiloState ∧
      Evm.Protocols.SiloV2.stepUser Evm.Protocols.SiloV2.witnessSiloState
        (.borrow Evm.Protocols.SiloV2.charlieAddr 800) = .ok s1 ∧
      Evm.Protocols.SiloV2.stepLiquidate s1 (.oracleUpdate 3_000) = .ok s2 ∧
      Evm.Protocols.SiloV2.isSolventBorrower s2 Evm.Protocols.SiloV2.charlieAddr = false ∧
      Evm.Protocols.SiloV2.stepLiquidate s2 (.liquidate Evm.Protocols.SiloV2.charlieAddr 300 1_000) = .ok s3 ∧
      Evm.Protocols.SiloV2.stepLiquidate s3 (.realizeBadDebt Evm.Protocols.SiloV2.charlieAddr 500) = .ok s4 ∧
      Reachable (Evm.Protocols.SiloV2.silov2System (· = Evm.Protocols.SiloV2.witnessSiloState)) s4 ∧
      Evm.Protocols.SiloV2.GlobalInv s4 ∧
      Evm.Protocols.SiloV2.convertToAssetsColl
        (Evm.Protocols.SiloV2.witnessSiloState.userCollShares Evm.Protocols.SiloV2.aliceAddr)
        Evm.Protocols.SiloV2.witnessSiloState.collateralAssets
        Evm.Protocols.SiloV2.witnessSiloState.totalCollShares = 1_000 ∧
      Evm.Protocols.SiloV2.convertToAssetsColl (s4.userCollShares Evm.Protocols.SiloV2.aliceAddr)
        s4.collateralAssets s4.totalCollShares = 500 ∧
      Evm.Protocols.SiloV2.stepUser s4 (.withdrawCollateral Evm.Protocols.SiloV2.aliceAddr 1_000) =
        .error (.Revert "NotEnoughLiquidity") ∧
      s4.protectedAssets = 500 ∧
      Evm.Protocols.SiloV2.stepUser s4 (.withdrawProtected Evm.Protocols.SiloV2.bobAddr 500) = .ok s5 ∧
      s5.protectedAssets = 0) ∧
    -- (3) Exactly fixed-maturity backup borrow + bad debt blocks floating depositor withdrawal
    (∃ s1 s2 s3,
      Evm.Protocols.Exactly.stepFloatingFixed Evm.Protocols.Exactly.witnessExactlyState
        (.borrowAtMaturity 700) = .ok s1 ∧ Evm.Protocols.Exactly.ExactlyGlobalInv s1 ∧
      Evm.Protocols.Exactly.stepLiquidate s1 (.setCollPrice 100) = .ok s2 ∧
      Evm.Protocols.Exactly.ExactlyGlobalInv s2 ∧
      Evm.Protocols.Exactly.stepLiquidate s2 (.liquidateFixed 700) = .ok s3 ∧
      Evm.Protocols.Exactly.ExactlyGlobalInv s3 ∧
      s3.borrowerColl = 0 ∧ s3.fixedPoolBorrowed = 600 ∧
      s3.actualBal < s3.floatingAssets ∧
      Evm.Protocols.Exactly.stepFloatingFixed s3 (.withdraw .alice 500) =
        .error (.Revert "InsufficientProtocolLiquidity")) ∧
    -- (4) Puffer slashing + exit fee + dailyWithdrawalLimit blocks bank-run redeem
    (∃ sSlashed sFeeMax,
      Evm.Protocols.Puffer.stepValidatorAdmin Evm.Protocols.Puffer.witnessPufferState
        (.validatorSlashing (40 * Evm.Protocols.Puffer.WAD)) = .ok sSlashed ∧
      Evm.Protocols.Puffer.PufferGlobalInv sSlashed ∧
      Evm.Protocols.Puffer.previewRedeemNet sSlashed (100 * Evm.Protocols.Puffer.WAD) <
        Evm.Protocols.Puffer.previewRedeemNet Evm.Protocols.Puffer.witnessPufferState
          (100 * Evm.Protocols.Puffer.WAD) ∧
      Evm.Protocols.Puffer.stepValidatorAdmin sSlashed (.setExitFeeBps 250) = .ok sFeeMax ∧
      Evm.Protocols.Puffer.PufferGlobalInv sFeeMax ∧
      Evm.Protocols.Puffer.previewRedeemNet sFeeMax (100 * Evm.Protocols.Puffer.WAD) <
        Evm.Protocols.Puffer.previewRedeemNet sSlashed (100 * Evm.Protocols.Puffer.WAD) ∧
      Evm.Protocols.Puffer.stepUser sFeeMax (.redeem .alice (100 * Evm.Protocols.Puffer.WAD)) =
        .error (.Revert "DailyWithdrawalLimitExceeded")) :=
  ⟨Evm.Protocols.GearboxV3.gearbox_cross_protocol_seam,
   Evm.Protocols.SiloV2.silov2_cross_protocol_seam,
   Evm.Protocols.Exactly.exactly_cross_protocol_seam,
   Evm.Protocols.Puffer.puffer_cross_protocol_seam⟩

end Evm.Ecosystem.CrossProtocolTop85
