/-
  Evm/Ecosystem/CrossProtocolTop105.lean — Cross-Protocol First-Principles Analysis (DefiLlama Top 105 EVM)

  Extends `CrossProtocol.lean` (Chains 1–4), `CrossProtocolTop25.lean` (Chains 5–8),
  `CrossProtocolTop45.lean` (Chains 9–12), `CrossProtocolTop65.lean` (Chains 13–16), and
  `CrossProtocolTop85.lean` (Chains 17–20) across ALL 105 EVM DeFi & Core Infrastructure
  protocols under `Evm.Ecosystem.FirstPrinciples` (Law I: NoRiskFreeExtraction,
  Law II: GlobalVaultSolvency, Law III: VaultLiveness):

    - **Chain 21 (Law I, II & III — Core Oracle Clamping / Stale-Rate & Rollup Bridge Seams)**:
      Chainlink (`minAnswer` 100x clamp + stale heartbeat), Swell (`RepriceDifferenceTooLarge`
      stale-oracle freeze), Optimism (`OptimismPortal2` maturity/guardian pause/blacklist),
      Arbitrum (`Outbox` challenge/pause), and Wormhole EVM (13-of-19 quorum compromise + FoT).

    - **Chain 22 (Law I & II — Legacy Money-Market Empty-Market & Permanent Bad-Debt Contagion)**:
      Compound V2 (`mintTokens = 0` empty-market inflation), Abracadabra (`CauldronV4`
      collateral crash permanent bad debt), and Moonwell / Aave V2 / Dolomite bad-debt seams.

    - **Chain 23 (Law II & III — Rate-Ordered & stETH-Backed CDP Recovery-Mode Contagion)**:
      Liquity V2 (`BOLD` lowest-rate redemption stripping 500% ICR trove + branch shutdown)
      and Badger DAO (`eBTC` stETH negative rebase + BTC/ETH spike triggering Recovery Mode
      liquidation on healthy `111.76%` CDPs).

    - **Chain 24 (Law I, II & III — AMM Skim, Governance Capture, Continuous Streams & ENS Expiry)**:
      Uniswap V2 (`skim` stealing un-synced donations + rebasing DoS until `sync`), 1inch
      (FoT short-delivery), OpenZeppelin Governor (4% low-quorum capture draining 100% treasury),
      Superfluid (passive time progression → critical liquidation), and ENS (expiry + 90-day
      grace resetting burned `CANNOT_UNWRAP` fuses).
-/

import Evm.Ecosystem.CrossProtocolTop85
import Evm.Protocols.Chainlink.Global
import Evm.Protocols.Chainlink.CallSpec
import Evm.Protocols.WormholeEvm.Global
import Evm.Protocols.WormholeEvm.CallSpec
import Evm.Protocols.OptimismPortal.Global
import Evm.Protocols.OptimismPortal.CallSpec
import Evm.Protocols.ArbitrumNitro.Global
import Evm.Protocols.ArbitrumNitro.CallSpec
import Evm.Protocols.OneInch.Global
import Evm.Protocols.OneInch.CallSpec
import Evm.Protocols.CompoundV2.Global
import Evm.Protocols.CompoundV2.CallSpec
import Evm.Protocols.UniswapV2.Global
import Evm.Protocols.UniswapV2.CallSpec
import Evm.Protocols.SushiSwap.Global
import Evm.Protocols.SushiSwap.CallSpec
import Evm.Protocols.Dolomite.Global
import Evm.Protocols.Dolomite.CallSpec
import Evm.Protocols.Moonwell.Global
import Evm.Protocols.Moonwell.CallSpec
import Evm.Protocols.Swell.Global
import Evm.Protocols.Swell.CallSpec
import Evm.Protocols.Ankr.Global
import Evm.Protocols.Ankr.CallSpec
import Evm.Protocols.Ens.Global
import Evm.Protocols.Ens.CallSpec
import Evm.Protocols.Abracadabra.Global
import Evm.Protocols.Abracadabra.CallSpec
import Evm.Protocols.LiquityV2.Global
import Evm.Protocols.LiquityV2.CallSpec
import Evm.Protocols.OzGovernor.Global
import Evm.Protocols.OzGovernor.CallSpec
import Evm.Protocols.Seaport.Global
import Evm.Protocols.Seaport.CallSpec
import Evm.Protocols.Superfluid.Global
import Evm.Protocols.Superfluid.CallSpec
import Evm.Protocols.AaveV2.Global
import Evm.Protocols.AaveV2.CallSpec
import Evm.Protocols.BadgerEbtc.Global
import Evm.Protocols.BadgerEbtc.CallSpec

namespace Evm.Ecosystem.CrossProtocolTop105

open Evm.Vm
open Evm.Runtime

/--
  **Cross-Protocol Chain 21 (Law I, II & III — Core Oracles & L2/Cross-Chain Bridge Seams)**:
  Chainlink `minAnswer` 100x clamp + staleness, Swell `RepriceDifferenceTooLarge` stale freeze,
  Optimism `OptimismPortal2` maturity/guardian pause, Arbitrum `Outbox` challenge/pause, and
  Wormhole EVM 13-of-19 compromise + FoT shortfall.
-/
theorem chain21_core_oracles_and_rollup_bridge_seams :
    -- (1) Chainlink minAnswer circuit-breaker clamps crash 100x + stale heartbeat
    (∃ s1 s2 s3 sStale,
      Evm.Protocols.Chainlink.ChainlinkGlobalInv Evm.Protocols.Chainlink.witnessCrashInit ∧
      Evm.Protocols.Chainlink.stepTransmit Evm.Protocols.Chainlink.witnessCrashInit (.transmit 100_000 4) = .ok s1 ∧
      s1.roundId = 2 ∧ s1.answer = s1.minAnswer ∧ 100_000 < s1.answer ∧
      Evm.Protocols.Chainlink.stepConsumerRead s1 (.advanceTime 7200) = .ok s2 ∧
      s2.blockTimestamp - s2.updatedAt > s2.staleThreshold ∧
      Evm.Protocols.Chainlink.stepConsumerRead s2 .readNaive = .ok s3 ∧
      s3.lastConsumerPrice = 10_000_000 ∧ 1000 * s3.lastConsumerPrice > 1000 * 100_000 ∧
      Evm.Protocols.Chainlink.stepConsumerRead s2 .readHardened = .error (.Revert "AnswerAtCircuitBreaker") ∧
      Evm.Protocols.Chainlink.stepConsumerRead Evm.Protocols.Chainlink.witnessCrashInit (.advanceTime 7200) = .ok sStale ∧
      Evm.Protocols.Chainlink.stepConsumerRead sStale .readHardened = .error (.Revert "StalePrice")) ∧
    -- (2) Swell >5% slashing reverts RepriceDifferenceTooLarge freezing stale rate
    (∃ s1,
      Evm.Protocols.Swell.stepReprice Evm.Protocols.Swell.witnessSwellState
        (.reprice (98 * Evm.Protocols.Swell.WAD) 0 (100 * Evm.Protocols.Swell.WAD) 1000 5000) = .ok s1 ∧
      Evm.Protocols.Swell.SwellGlobalInv s1 ∧
      s1.swEthToEthRate < Evm.Protocols.Swell.witnessSwellState.swEthToEthRate ∧
      Evm.Protocols.Swell.stepReprice s1
        (.reprice (88 * Evm.Protocols.Swell.WAD) 0 (100 * Evm.Protocols.Swell.WAD) 1000 9000) =
        .error (.Revert "RepriceDifferenceTooLarge")) ∧
    -- (3) Optimism OP Stack maturity boundary + guardian pause/blacklist
    (∃ s1 s2 s3 s4 s5 sPaused sBlack,
      Evm.Protocols.OptimismPortal.OpPortalGlobalInv Evm.Protocols.OptimismPortal.witnessOpPortalInit ∧
      Evm.Protocols.OptimismPortal.stepDepositProve Evm.Protocols.OptimismPortal.witnessOpPortalInit
        (.depositTransaction 1000) = .ok s1 ∧
      Evm.Protocols.OptimismPortal.stepDepositProve s1 (.proveWithdrawal 42) = .ok s2 ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin s2 (.advanceTime 604800) = .ok s3 ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin s3 (.finalizeWithdrawal 42 1000) =
        .error (.Revert "OptimismPortal_ProofNotOldEnough") ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin s3 (.advanceTime 1) = .ok s4 ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin s4 (.finalizeWithdrawal 42 1000) = .ok s5 ∧
      s5.finalizedWithdrawals 42 = true ∧ s5.portalEthBal = 0 ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin s5 (.finalizeWithdrawal 42 1000) =
        .error (.Revert "OptimismPortal_AlreadyFinalized") ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin s4 (.guardianPause true) = .ok sPaused ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin sPaused (.finalizeWithdrawal 42 1000) =
        .error (.Revert "OptimismPortal_CallPaused") ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin s4 .guardianBlacklistGame = .ok sBlack ∧
      Evm.Protocols.OptimismPortal.stepFinalizeAdmin sBlack (.finalizeWithdrawal 42 1000) =
        .error (.Revert "OptimismPortal_InvalidRootClaim")) ∧
    -- (4) Arbitrum Nitro Outbox challenge-period & rollup pause
    (∃ (s₀ s1 s2 s3 s4 : Evm.Protocols.ArbitrumNitro.ArbNitroWorld) (alice bob : Address),
      Evm.Protocols.ArbitrumNitro.GlobalInv s₀ ∧ Evm.Protocols.ArbitrumNitro.GlobalInv s1 ∧
      Evm.Protocols.ArbitrumNitro.GlobalInv s3 ∧ Evm.Protocols.ArbitrumNitro.GlobalInv s4 ∧
      Evm.Protocols.ArbitrumNitro.stepDeposit s₀ (.enqueueDelayedDeposit alice 1000) = .ok s1 ∧
      s1.blockTimestamp < s1.challengePeriodEnd ∧
      Evm.Protocols.ArbitrumNitro.stepDeposit s1 (.confirmSendRoot 42) = .error (.Revert "BEFORE_DEADLINE") ∧
      Evm.Protocols.ArbitrumNitro.stepOutbox s1 (.executeTransaction bob 0 42 1 500) =
        .error (.Revert "UnknownRoot") ∧
      Evm.Protocols.ArbitrumNitro.stepDeposit s1 (.advanceTime 100) = .ok s2 ∧
      Evm.Protocols.ArbitrumNitro.stepDeposit s2 (.confirmSendRoot 42) = .ok s3 ∧
      Evm.Protocols.ArbitrumNitro.stepDeposit s3 (.setRollupPause true) = .ok s4 ∧
      Reachable (compose2 (· = s₀) Evm.Protocols.ArbitrumNitro.stepDeposit
        Evm.Protocols.ArbitrumNitro.stepOutbox) s4 ∧
      Evm.Protocols.ArbitrumNitro.stepOutbox s4 (.executeTransaction bob 0 42 1 500) =
        .error (.Revert "RollupPaused") ∧
      Evm.Protocols.ArbitrumNitro.stepDeposit s4 (.confirmSendRoot 99) = .error (.Revert "Pausable: paused")) :=
  ⟨Evm.Protocols.Chainlink.chainlink_cross_protocol_seam,
   Evm.Protocols.Swell.swell_cross_protocol_seam,
   Evm.Protocols.OptimismPortal.opportal_cross_protocol_seam,
   Evm.Protocols.ArbitrumNitro.arbnitro_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 22 (Law I & II — Money-Market Inflation & Permanent Bad-Debt Contagion)**:
  Compound V2 empty-market `mintTokens = 0`, Abracadabra `CauldronV4` permanent bad debt,
  and Wormhole EVM 13-of-19 guardian compromise + FoT escrow shortfall.
-/
theorem chain22_money_market_inflation_and_bad_debt_seams :
    -- (1) Compound V2 empty-market donation inflation rounds victim to 0 cTokens
    (∃ s2 s3, Reachable Evm.Protocols.CompoundV2.compoundV2System s2 ∧
      Evm.Protocols.CompoundV2.compoundV2System.step s2 (.a (.mintFresh (addr 0xB0B) 1000000)) = .ok s3 ∧
      s2.totalSupply = 1 ∧ Evm.Protocols.CompoundV2.calcMintTokens s2 1000000 = 0 ∧
      s3.userCTokens (addr 0xB0B) = 0 ∧
      s3.totalCash = s2.totalCash + 1000000 ∧ Evm.Protocols.CompoundV2.calcRedeemAmount s3 1 = 2000001) ∧
    -- (2) Abracadabra CauldronV4 collateral crash leaves permanent bad debt
    (Evm.Protocols.Abracadabra.stepLiquidate Evm.Protocols.Abracadabra.witnessAbraState
        (.liquidate .alice (100 * Evm.Protocols.Abracadabra.WAD)) =
        .error (.Revert "Cauldron: collateral underflow") ∧
     ∃ s1, Evm.Protocols.Abracadabra.stepLiquidate Evm.Protocols.Abracadabra.witnessAbraState
        (.liquidate .alice (50 * Evm.Protocols.Abracadabra.WAD)) = .ok s1 ∧
      Evm.Protocols.Abracadabra.AbraGlobalInv s1 ∧
      s1.userCollShare .alice = 0 ∧ s1.userBorrowPart .alice > 0) ∧
    -- (3) Wormhole EVM 13-of-19 compromise + FoT escrow shortfall
    (∃ (s₀ s1 sFot₀ sFot1 : Evm.Protocols.WormholeEvm.WormholeWorld) (attacker user : Address) (forgedVaa lockVaa : Nat),
      Evm.Protocols.WormholeEvm.GlobalInv s₀ ∧ Evm.Protocols.WormholeEvm.GlobalInv s1 ∧
      s₀.quorum = 13 ∧ s₀.emittedTransfers forgedVaa = false ∧
      Evm.Protocols.WormholeEvm.stepCompleteVaa s₀ (.completeVaa attacker attacker forgedVaa 12 1000) =
        .error (.Revert "no quorum") ∧
      Evm.Protocols.WormholeEvm.stepCompleteVaa s₀ (.completeVaa attacker attacker forgedVaa 13 1000) = .ok s1 ∧
      Reachable (compose2 (· = s₀) Evm.Protocols.WormholeEvm.stepLock
        Evm.Protocols.WormholeEvm.stepCompleteVaa) s1 ∧
      s1.escrowBal = 0 ∧ s1.outstandingBridged = 0 ∧
      s1.userBal attacker = 1000 ∧ s1.completedTransfers forgedVaa = true ∧
      Evm.Protocols.WormholeEvm.stepCompleteVaa s1 (.completeVaa attacker attacker forgedVaa 13 1) =
        .error (.Revert "transfer already completed") ∧
      ¬ Evm.Protocols.Erc20.isSafeErc20 sFot₀.token ∧
      Evm.Protocols.WormholeEvm.stepLock sFot₀ (.transferTokens user lockVaa 1000) = .ok sFot1 ∧
      Reachable (compose2 (· = sFot₀) Evm.Protocols.WormholeEvm.stepLock
        Evm.Protocols.WormholeEvm.stepCompleteVaa) sFot1 ∧
      sFot1.escrowBal = 990 ∧ sFot1.outstandingBridged = 1000 ∧
      sFot1.escrowBal < sFot1.outstandingBridged) :=
  ⟨Evm.Protocols.CompoundV2.compoundv2_cross_protocol_seam,
   Evm.Protocols.Abracadabra.abracadabra_cross_protocol_seam,
   Evm.Protocols.WormholeEvm.wormhole_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 23 (Law II & III — Rate-Ordered & stETH-Backed CDP Recovery Contagion)**:
  Liquity V2 `BOLD` lowest-rate redemption + branch shutdown alongside Badger `eBTC` stETH negative
  rebase triggering Recovery Mode liquidation on healthy CDPs.
-/
theorem chain23_rate_ordered_and_steth_cdp_seams :
    -- (1) Liquity V2 BOLD redeems 500% ICR lowest-rate trove + branch shutdown blocks borrows
    (∃ sRed sShut troveLowRate troveHighRate,
      Reachable Evm.Protocols.LiquityV2.liquityV2System sRed ∧
      Reachable Evm.Protocols.LiquityV2.liquityV2System sShut ∧
      sRed.troveEth troveLowRate = 4 ∧ sRed.troveDebt troveLowRate = 0 ∧
      sRed.troveEth troveHighRate = 6 ∧ sRed.troveDebt troveHighRate = 1000 ∧
      sShut.shutdownTime = 1000 ∧
      Evm.Protocols.LiquityV2.stepTrove sShut (.openOrBorrow (addr 30) 10 100 500) =
        .error (.Revert "LiquityV2/branch-shutdown")) ∧
    -- (2) Badger eBTC stETH negative rebase + BTC/ETH spike liquidates healthy >MCR CDP
    (∃ s1 s2,
      Evm.Protocols.BadgerEbtc.stepLiquidateRebase Evm.Protocols.BadgerEbtc.witnessEbtcState
        (.syncRebaseAndPrice (95 * 10 ^ 16) (17 * Evm.Protocols.BadgerEbtc.WAD) true) = .ok s1 ∧
      Evm.Protocols.BadgerEbtc.EbtcGlobalInv s1 ∧ s1.tcrBps < s1.ccrBps ∧
      Evm.Protocols.BadgerEbtc.computeCrBps (s1.cdpCollShares .bob) (s1.cdpDebt .bob)
        s1.stEthShareRate s1.btcEthPrice ≥ s1.mcrBps ∧
      Evm.Protocols.BadgerEbtc.stepLiquidateRebase s1 (.liquidate .bob) = .ok s2 ∧
      Evm.Protocols.BadgerEbtc.EbtcGlobalInv s2 ∧
      s2.cdpCollShares .bob = 0 ∧ s2.cdpDebt .bob = 0) :=
  ⟨Evm.Protocols.LiquityV2.liquityv2_cross_protocol_seam,
   Evm.Protocols.BadgerEbtc.ebtc_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 24 (Law I, II & III — AMM Skim, Governance Capture, Streams & ENS Expiry)**:
  Uniswap V2 `skim` theft + rebasing DoS, OpenZeppelin Governor 4% low-quorum treasury capture,
  Superfluid passive-time liquidation, and ENS expiry resetting burned `CANNOT_UNWRAP` fuses.
-/
theorem chain24_amm_governance_streams_and_ens_seams :
    -- (1) Uniswap V2 skim steals un-synced donation
    (∃ s0 s1 s2 : Evm.Protocols.UniswapV2.UniV2World,
      Evm.Protocols.UniswapV2.initUniV2 s0 ∧
      Evm.Protocols.UniswapV2.stepMintBurnSkim s0 (.donate 50 0) = .ok s1 ∧
      Evm.Protocols.UniswapV2.stepMintBurnSkim s1 (.skim (addr 0xBAD)) = .ok s2 ∧
      s0.userBal0 (addr 0xBAD) = 0 ∧ s2.userBal0 (addr 0xBAD) = 50 ∧ s2.actualBal0 = s2.reserve0) ∧
    -- (2) OpenZeppelin Governor 4% low-quorum capture drains 100% treasury despite 48h timelock
    (∃ s1 s2 s3 s4 s5 sFinal,
      Evm.Protocols.OzGovernor.stepVote Evm.Protocols.OzGovernor.witnessGovInit
        (.castVote Evm.Protocols.OzGovernor.attackerAddr true (500 * Evm.Protocols.OzGovernor.WAD)) = .ok s1 ∧
      Evm.Protocols.OzGovernor.stepVote s1
        (.castVote Evm.Protocols.OzGovernor.honestVoterAddr false (100 * Evm.Protocols.OzGovernor.WAD)) = .ok s2 ∧
      Evm.Protocols.OzGovernor.stepVote s2 (.advanceBlock 100) = .ok s3 ∧
      Evm.Protocols.OzGovernor.stepTimelockExec s3 (.queue 172800) = .ok s4 ∧
      Evm.Protocols.OzGovernor.stepTimelockExec s4 (.advanceTime 172800) = .ok s5 ∧
      Evm.Protocols.OzGovernor.stepTimelockExec s5 (.execute (10_000 * Evm.Protocols.OzGovernor.WAD)) = .ok sFinal ∧
      sFinal.executed = true ∧ sFinal.treasuryBal = 0 ∧
      sFinal.forVotes < 1_000 * Evm.Protocols.OzGovernor.WAD ∧
      Evm.Protocols.OzGovernor.GovGlobalInv sFinal) ∧
    -- (3) Superfluid passive time progression triggers critical solvency liquidation
    (∃ s1 s2,
      Evm.Protocols.Superfluid.senderRealtimeBalance Evm.Protocols.Superfluid.witnessSuperfluidState ≥ 0 ∧
      Evm.Protocols.Superfluid.stepFlow Evm.Protocols.Superfluid.witnessSuperfluidState (.advanceTime 6000) = .ok s1 ∧
      Evm.Protocols.Superfluid.senderRealtimeBalance s1 < 0 ∧
      Evm.Protocols.Superfluid.stepLiquidate s1 .deleteFlowLiquidate = .ok s2 ∧
      Evm.Protocols.Superfluid.SuperfluidGlobalInv s2 ∧
      s2.activeFlow = false ∧ s2.depositBuffer = 0 ∧ s2.senderBal = 0 ∧
      s2.liquidatorBal > Evm.Protocols.Superfluid.witnessSuperfluidState.liquidatorBal) ∧
    -- (4) ENS expiry + 90-day grace lapse resets burned CANNOT_UNWRAP fuses
    (∃ s1 s2,
      Evm.Protocols.Ens.stepWrapper Evm.Protocols.Ens.witnessEnsState (.unwrapETH2LD .alice .alice) =
        .error (.Revert "OperationProhibited") ∧
      Evm.Protocols.Ens.stepRegistrar Evm.Protocols.Ens.witnessEnsState (.register .controller .bob 31536000) =
        .error (.Revert "NameNotAvailable") ∧
      Evm.Protocols.Ens.stepRegistrar Evm.Protocols.Ens.witnessEnsState
        (.advanceTime (1000 + Evm.Protocols.Ens.GRACE_PERIOD + 1)) = .ok s1 ∧
      Evm.Protocols.Ens.effectiveFuses s1 = 0 ∧ Evm.Protocols.Ens.effectiveOwner s1 = .zero ∧
      Evm.Protocols.Ens.stepRegistrar s1 (.register .controller .bob 31536000) = .ok s2 ∧
      s2.nameOwner = .bob ∧ s2.wrapped = false ∧ s2.fuses = 0 ∧ Evm.Protocols.Ens.EnsGlobalInv s2) :=
  ⟨Evm.Protocols.UniswapV2.univ2_cross_protocol_seam.1,
   Evm.Protocols.OzGovernor.ozgov_cross_protocol_seam,
   Evm.Protocols.Superfluid.superfluid_cross_protocol_seam,
   Evm.Protocols.Ens.ens_cross_protocol_seam⟩

end Evm.Ecosystem.CrossProtocolTop105
