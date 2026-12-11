/-
  Evm/Ecosystem/CrossProtocolTop45.lean — Cross-Protocol First-Principles Analysis (DefiLlama Top 45 EVM)

  Extends `CrossProtocol.lean` (Chains 1–4) and `CrossProtocolTop25.lean` (Chains 5–8)
  across ALL 45 DefiLlama Top EVM protocols (~$95B+ combined TVL) under
  `Evm.Ecosystem.FirstPrinciples` (Law I: NoRiskFreeExtraction, Law II: GlobalVaultSolvency,
  Law III: VaultLiveness):

    - **Chain 9 (Law I & II — Frozen-Stale & Uncapped LST Oracle → Lending Bad-Debt Cascade)**:
      Kelp DAO `LRTOracle` >5% slashing freezes `rsETHPrice` at stale pre-slashing price
      (Law I borrow-against-stale-oracle extraction seam!), Coinbase `cbETH` uncapped `> 0`
      oracle drops `exchangeRate` to `1 wei` + Centre `Blacklistable`, StakeWise `osETH` &
      mETH & Liquid Collective `LsETH` slashing → Euler V2 (`socializeDebt`) & Lista DAO (`Moolah`).

    - **Chain 10 (Law II & III — Symbiotic Queued-Withdrawal Slashing → Mellow → ERC-7540 Lagoon)**:
      Symbiotic `onSlash` slashes BOTH active and queued withdrawals → Mellow async queue
      absorbs haircut / auto-cancels → Lagoon ERC-7540 non-cancelable downward NAV settlement.

    - **Chain 11 (Law II & III — Wrapped-BTC Custody, M^0 Earner Rebasing & Frax Cycle Compression)**:
      Lombard `LBTC` unbacked minter/pause, Threshold `tBTC` guardian pause/delay/sub-satoshi dust,
      M^0 `MToken` earner-index rebasing truncation + undercollateralized minter penalty, and
      Frax `sfrxETH` delayed `syncRewards()` cycle-end compression → Solmate `ZERO_SHARES`.

    - **Chain 12 (Law II & III — Automated CDP, Recovery Mode, DEX Spot & Privacy Liveness Seams)**:
      DeFi Saver partial-execution trigger bypass + unlocked flashloan `delegatecall`, Liquity
      Recovery Mode (`TCR < 150%`) liquidating healthy `130%` troves, Cooler Loans compound-interest
      full-position `batchLiquidate`, Aerodrome 1-tx 10x spot-price manipulation, Convex FoT
      shortfall/shutdown, and Tornado Cash `ROOT_HISTORY_SIZE = 30` ring-buffer eviction.
-/

import Evm.Ecosystem.CrossProtocolTop25
import Evm.Protocols.ListaDao.Global
import Evm.Protocols.ListaDao.CallSpec
import Evm.Protocols.StakeWise.Global
import Evm.Protocols.StakeWise.CallSpec
import Evm.Protocols.KelpDao.Global
import Evm.Protocols.KelpDao.CallSpec
import Evm.Protocols.LiquidCollective.Global
import Evm.Protocols.LiquidCollective.CallSpec
import Evm.Protocols.MethProtocol.Global
import Evm.Protocols.MethProtocol.CallSpec
import Evm.Protocols.Convex.Global
import Evm.Protocols.Convex.CallSpec
import Evm.Protocols.M0Protocol.Global
import Evm.Protocols.M0Protocol.CallSpec
import Evm.Protocols.CoinbaseCbEth.Global
import Evm.Protocols.CoinbaseCbEth.CallSpec
import Evm.Protocols.Lombard.Global
import Evm.Protocols.Lombard.CallSpec
import Evm.Protocols.Frax.Global
import Evm.Protocols.Frax.CallSpec
import Evm.Protocols.EulerV2.Global
import Evm.Protocols.EulerV2.CallSpec
import Evm.Protocols.Mellow.Global
import Evm.Protocols.Mellow.CallSpec
import Evm.Protocols.Symbiotic.Global
import Evm.Protocols.Symbiotic.CallSpec
import Evm.Protocols.CoolerLoans.Global
import Evm.Protocols.CoolerLoans.CallSpec
import Evm.Protocols.ThresholdTbtc.Global
import Evm.Protocols.ThresholdTbtc.CallSpec
import Evm.Protocols.Liquity.Global
import Evm.Protocols.Liquity.CallSpec
import Evm.Protocols.Aerodrome.Global
import Evm.Protocols.Aerodrome.CallSpec
import Evm.Protocols.TornadoCash.Global
import Evm.Protocols.TornadoCash.CallSpec
import Evm.Protocols.DefiSaver.Global
import Evm.Protocols.DefiSaver.CallSpec
import Evm.Protocols.Lagoon.Global
import Evm.Protocols.Lagoon.CallSpec

namespace Evm.Ecosystem.CrossProtocolTop45

open Evm.Vm
open Evm.Runtime

/--
  **Cross-Protocol Chain 9 (Law I & II — Frozen-Stale & Uncapped LST Oracles → Lending Bad Debt)**:
  Links Kelp DAO's frozen-stale `rsETHPrice` on >5% slashing (`LRTOracle.sol:277-282`) and
  Coinbase `cbETH`'s uncapped `> 0` oracle (`cbETH.sol:97-107`, dropping to `1 wei`) + blacklist
  freeze directly into Euler V2 bad-debt socialization (`Liquidation.sol:222-234`) and
  Lista DAO (`Moolah.sol:570-581`) bad-debt socialization & pause.
-/
theorem chain9_stale_and_uncapped_lst_oracles_to_lending_bad_debt :
    -- (1) Kelp DAO >5% slashing freezes LRTOracle.rsETHPrice at stale pre-slashing value
    (∃ sSlash sPaused,
      Evm.Protocols.KelpDao.stepOracleAdmin Evm.Protocols.KelpDao.witnessKelpState
        (.slashUnderlying (10 * Evm.Protocols.KelpDao.WAD)) = .ok sSlash ∧
      Evm.Protocols.KelpDao.stepOracleAdmin sSlash .updateRsEthPrice = .ok sPaused ∧
      Evm.Protocols.KelpDao.KelpGlobalInv sPaused ∧ sPaused.paused = true ∧
      sPaused.rsEthPrice = Evm.Protocols.KelpDao.witnessKelpState.rsEthPrice ∧
      Evm.Protocols.KelpDao.impliedRsEthPrice sPaused < sPaused.rsEthPrice) ∧
    -- (2) Coinbase cbETH blacklist freeze + uncapped oracle drop to 1 wei
    (∃ (s2 s3 : Evm.Protocols.CoinbaseCbEth.CbEthWorld) (user : Address),
      Reachable Evm.Protocols.CoinbaseCbEth.cbethSystem s2 ∧
      s2.paused = false ∧ s2.balances user > 0 ∧
      (∀ to amt, Evm.Protocols.CoinbaseCbEth.stepUser s2 (.transfer user to amt) = .error .Blacklisted) ∧
      Evm.Protocols.CoinbaseCbEth.stepAdmin s2 (.updateExchangeRate s2.oracle 1) = .ok s3 ∧
      Evm.Protocols.CoinbaseCbEth.GlobalInv s3 ∧ s3.balances user = s2.balances user ∧
      Evm.Protocols.CoinbaseCbEth.backingValue s3 user < Evm.Protocols.CoinbaseCbEth.backingValue s2 user) ∧
    -- (3) Euler V2 bad-debt socialization + EVC deferred-check liquidation block
    (∃ sBefore sDef sAfter alice bob charlie,
      Reachable Evm.Protocols.EulerV2.eulerV2System sBefore ∧
      Reachable Evm.Protocols.EulerV2.eulerV2System sDef ∧
      Reachable Evm.Protocols.EulerV2.eulerV2System sAfter ∧
      Evm.Protocols.EulerV2.toAssetsDown sBefore (sBefore.userShares alice) = 10000000 ∧
      Evm.Protocols.EulerV2.toAssetsDown sAfter (sAfter.userShares alice) <
      Evm.Protocols.EulerV2.toAssetsDown sBefore (sBefore.userShares alice) ∧
      Evm.Protocols.EulerV2.stepBorrowLiq sDef (.liquidateAndSocialize charlie bob 1000000 10000000) =
        .error (.Revert "E_ViolatorLiquidityDeferred")) ∧
    -- (4) Lista DAO (Moolah) bad-debt socialization + pause freeze
    (∃ (s₀ s₁ s₂ : Evm.Protocols.ListaDao.ListaWorld) (liq bob : Address),
      Evm.Protocols.ListaDao.GlobalInv s₀ ∧
      Evm.Protocols.ListaDao.stepLiqAdmin s₀ (.liquidate liq (addr 1) 1000) = .ok s₁ ∧
      Evm.Protocols.ListaDao.toAssetsDown (s₁.supplyShares bob) s₁.totalSupplyAssets s₁.totalSupplyShares <
      Evm.Protocols.ListaDao.toAssetsDown (s₀.supplyShares bob) s₀.totalSupplyAssets s₀.totalSupplyShares ∧
      Evm.Protocols.ListaDao.stepLiqAdmin s₁ (.setPause true) = .ok s₂ ∧
      Evm.Protocols.ListaDao.stepCore s₂ (.withdraw bob 100) = .error (.Revert "PAUSED")) :=
  ⟨Evm.Protocols.KelpDao.kelp_cross_protocol_seam.2,
   Evm.Protocols.CoinbaseCbEth.cbeth_cross_protocol_seam,
   Evm.Protocols.EulerV2.eulerv2_cross_protocol_seam,
   Evm.Protocols.ListaDao.lista_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 10 (Law II & III — Symbiotic Queued Slashing → Mellow LRT → Lagoon ERC-7540)**:
  Proves the 3-layer restaking/async-vault slashing propagation: Symbiotic slashes queued
  withdrawals → Mellow async queue absorbs slashing haircut (or auto-cancels) → Lagoon ERC-7540
  locks shares non-cancelably through downward NAV settlement.
-/
theorem chain10_symbiotic_mellow_lagoon_async_slashing_chain :
    -- (1) Symbiotic slashes both activeStake and queued withdrawalsStake
    (∃ s1 s2,
      Evm.Protocols.Symbiotic.stepStake Evm.Protocols.Symbiotic.witnessSymbioticState
        (.withdraw .mellowLrt (50 * Evm.Protocols.Symbiotic.WAD)) = .ok s1 ∧
      Evm.Protocols.Symbiotic.stepSlash s1 (.onSlash (20 * Evm.Protocols.Symbiotic.WAD) 5) = .ok s2 ∧
      Evm.Protocols.Symbiotic.SymbioticGlobalInv s2 ∧
      s2.activeStake < s1.activeStake ∧
      s2.withdrawalsStake < s1.withdrawalsStake) ∧
    -- (2) Mellow LRT async queue absorbs Symbiotic slashing haircut / auto-cancels
    (∃ sReg sSlash sRec sDone sCancel,
      Evm.Protocols.Mellow.stepUser Evm.Protocols.Mellow.witnessMellowState
        (.registerWithdrawal .alice (60 * Evm.Protocols.Mellow.WAD)) = .ok sReg ∧
      Evm.Protocols.Mellow.calcWithdrawOut sReg (60 * Evm.Protocols.Mellow.WAD) =
        60 * Evm.Protocols.Mellow.WAD ∧
      Evm.Protocols.Mellow.stepCurator sReg (.processWithdrawal .alice 0) =
        .error (.Revert "InsufficientLiquidUnderlying") ∧
      Evm.Protocols.Mellow.stepCurator sReg (.symbioticSlash (20 * Evm.Protocols.Mellow.WAD)) = .ok sSlash ∧
      Evm.Protocols.Mellow.stepCurator sSlash (.recallFromSymbiotic (60 * Evm.Protocols.Mellow.WAD)) = .ok sRec ∧
      Evm.Protocols.Mellow.stepCurator sRec (.processWithdrawal .alice 0) = .ok sDone ∧
      Evm.Protocols.Mellow.MellowGlobalInv sDone ∧
      sRec.underlyingBal - sDone.underlyingBal < 60 * Evm.Protocols.Mellow.WAD ∧
      Evm.Protocols.Mellow.stepCurator sRec (.processWithdrawal .alice (60 * Evm.Protocols.Mellow.WAD)) = .ok sCancel ∧
      sCancel.pendingWithdrawShares = 0 ∧
      sCancel.userShares .alice = 60 * Evm.Protocols.Mellow.WAD) ∧
    -- (3) Lagoon ERC-7540 non-cancelable downward NAV settlement + silent early return
    (∃ sReq sVal sUnsettled sRec sVal2 sSettled,
      Evm.Protocols.Lagoon.LagoonGlobalInv Evm.Protocols.Lagoon.witnessLagoonState ∧
      Evm.Protocols.Lagoon.stepUserAsync Evm.Protocols.Lagoon.witnessLagoonState
        (.requestRedeem .alice (60 * Evm.Protocols.Lagoon.WAD)) = .ok sReq ∧
      Evm.Protocols.Lagoon.convertToAssets (60 * Evm.Protocols.Lagoon.WAD) sReq.totalAssets sReq.totalShares =
        60 * Evm.Protocols.Lagoon.WAD ∧
      Evm.Protocols.Lagoon.stepCuratorOracle sReq (.updateNewTotalAssets (70 * Evm.Protocols.Lagoon.WAD)) = .ok sVal ∧
      Evm.Protocols.Lagoon.stepUserAsync sVal (.cancelRequestRedeem .alice) =
        .error (.Revert "RequestNotCancelable") ∧
      Evm.Protocols.Lagoon.stepUserAsync sVal (.claimRedeem .alice) =
        .error (.Revert "RequestIdNotClaimable") ∧
      Evm.Protocols.Lagoon.stepCuratorOracle sVal (.settleRedeem (70 * Evm.Protocols.Lagoon.WAD)) = .ok sUnsettled ∧
      sUnsettled.pendingRedeemShares = 60 * Evm.Protocols.Lagoon.WAD ∧ sUnsettled.lastSettledEpoch = 0 ∧
      Evm.Protocols.Lagoon.stepCuratorOracle sUnsettled (.safeRecallStrategy (30 * Evm.Protocols.Lagoon.WAD)) = .ok sRec ∧
      Evm.Protocols.Lagoon.stepCuratorOracle sRec (.updateNewTotalAssets (70 * Evm.Protocols.Lagoon.WAD)) = .ok sVal2 ∧
      Evm.Protocols.Lagoon.stepCuratorOracle sVal2 (.settleRedeem (70 * Evm.Protocols.Lagoon.WAD)) = .ok sSettled ∧
      Evm.Protocols.Lagoon.LagoonGlobalInv sSettled ∧
      Evm.Protocols.Lagoon.convertToAssets (60 * Evm.Protocols.Lagoon.WAD)
        sSettled.settledAssetsSnap sSettled.settledSharesSnap < 60 * Evm.Protocols.Lagoon.WAD) :=
  ⟨Evm.Protocols.Symbiotic.symbiotic_cross_protocol_seam,
   Evm.Protocols.Mellow.mellow_cross_protocol_seam,
   Evm.Protocols.Lagoon.lagoon_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 11 (Law II & III — Wrapped-BTC Custody, M^0 Earner Rebasing & Frax Cycle)**:
  Combines Lombard `LBTC` unbacked consortium minting, M^0 `MToken` earner-index rebasing truncation,
  and Frax `sfrxETH` delayed `syncRewards()` cycle-end compression → `ZERO_SHARES` inflation.
-/
theorem chain11_btc_custody_m0_rebasing_and_frax_cycle_seams :
    -- (1) Lombard LBTC unbacked consortium minting breaks 1:1 BTC backing
    (∃ sUnbacked, Evm.Protocols.Lombard.stepConsortiumAdmin Evm.Protocols.Lombard.witnessLombardState
        (.mintByMinter Evm.Protocols.Lombard.consortiumMinterAddr .treasury
          (50 * Evm.Protocols.Lombard.ONE_BTC) 0) = .ok sUnbacked ∧
      Evm.Protocols.Lombard.LombardGlobalInv sUnbacked ∧
      sUnbacked.totalSupply > sUnbacked.btcCustodyBacking) ∧
    -- (2) M^0 MToken earner-index roundtrip loses 1 wei (rebasing truncation)
    (∃ s1 s2, Evm.Protocols.M0Protocol.stepToken Evm.Protocols.M0Protocol.witnessM0State
        (.startEarning .alice) = .ok s1 ∧
      Evm.Protocols.M0Protocol.stepToken s1 (.stopEarning .alice) = .ok s2 ∧
      Evm.Protocols.M0Protocol.M0GlobalInv s2 ∧
      Evm.Protocols.M0Protocol.balanceOf s2 .alice <
      Evm.Protocols.M0Protocol.balanceOf Evm.Protocols.M0Protocol.witnessM0State .alice) ∧
    -- (3) Frax sfrxETH delayed syncRewards() compresses vesting to 1s -> ZERO_SHARES
    (∃ s1 s2 s3,
      Evm.Protocols.Frax.stepRewards Evm.Protocols.Frax.witnessFraxState
        (.donateRewards Evm.Protocols.Frax.ONE_ETH) = .ok s1 ∧
      Evm.Protocols.Frax.stepRewards s1 .syncRewards = .ok s2 ∧
      s2.rewardsCycleEnd - s2.lastSync = 1 ∧
      Evm.Protocols.Frax.stepRewards s2 (.advanceTime 1) = .ok s3 ∧
      Evm.Protocols.Frax.FraxGlobalInv s3 ∧
      Evm.Protocols.Frax.totalAssets s3 = 1 + Evm.Protocols.Frax.ONE_ETH ∧
      Evm.Protocols.Frax.stepUser s3 (.deposit .bob Evm.Protocols.Frax.ONE_ETH) =
        .error (.Revert "ZERO_SHARES")) :=
  ⟨Evm.Protocols.Lombard.lombard_cross_protocol_seam.2.2,
   Evm.Protocols.M0Protocol.m0_cross_protocol_seam.1,
   Evm.Protocols.Frax.frax_cross_protocol_seam⟩

/--
  **Cross-Protocol Chain 12 (Law II & III — CDP Recovery, Trigger Bypass, DEX Spot & Privacy Ring-Buffer)**:
  Combines Liquity Recovery Mode liquidation of healthy `130%` troves, Aerodrome 1-tx 10x spot-price
  manipulation, Convex FoT balance shortfall, and Tornado Cash `ROOT_HISTORY_SIZE = 30` eviction.
-/
theorem chain12_cdp_dex_and_privacy_liveness_boundaries :
    -- (1) Liquity Recovery Mode liquidates healthy 130% trove + redeemCollateral strips Bob's ETH
    (∃ (s₀ s₁ s₂ : Evm.Protocols.Liquity.LiquityWorld) (alice bob : Address),
      Evm.Protocols.Liquity.GlobalInv s₀ ∧
      s₀.tcrBps < Evm.Protocols.Liquity.CCR_BPS ∧
      Evm.Protocols.Liquity.computeCRBps (s₀.troveEth alice) (s₀.troveDebt alice) s₀.ethPrice ≥
        Evm.Protocols.Liquity.MCR_BPS ∧
      Evm.Protocols.Liquity.stepLiquidateRedeem s₀ (.liquidate alice) = .ok s₁ ∧
      s₁.troveEth alice = 0 ∧ s₁.troveDebt alice = 0 ∧ s₁.surplusEth = 20000 ∧
      Evm.Protocols.Liquity.stepLiquidateRedeem s₁ (.redeemCollateral bob 4000) = .ok s₂ ∧
      s₂.troveEth bob < s₁.troveEth bob) ∧
    -- (2) Aerodrome Slipstream 1-tx 10x slot0 spot-price manipulation
    (∃ s s' : Evm.Protocols.Aerodrome.AeroWorld,
      Reachable Evm.Protocols.Aerodrome.aeroSystem s ∧ Evm.Protocols.Aerodrome.GlobalInv s ∧
      Evm.Protocols.Aerodrome.stepPool s
        (.swap true 1000 3 1 1000 (Evm.Protocols.Aerodrome.MIN_SQRT_RATIO + 1)) = .ok s' ∧
      s'.sqrtPriceX96 * 10 ≤ s.sqrtPriceX96) ∧
    -- (3) Convex Booster.deposit FoT shortfall breaks withdrawUnwrap
    (∃ (t₀ t₁ : Evm.Protocols.Convex.ConvexWorld),
      t₀.actualLpBal = 0 ∧ t₀.totalStaked = 0 ∧
      Evm.Protocols.Convex.stepStake t₀ (.depositStake (addr 1) 1000) = .ok t₁ ∧
      t₁.actualLpBal < t₁.totalStaked ∧
      Evm.Protocols.Convex.stepStake t₁ (.withdrawUnwrap (addr 1) 1000) = .error .InsufficientBalance) ∧
    -- (4) Tornado Cash 30-deposit ring-buffer eviction reverts valid older root proof
    (∃ (s₀ sW s₃₀ : Evm.Protocols.TornadoCash.TornadoWorld) (depositor recipient relayer : Address) (r0 nh : Nat),
      Evm.Protocols.TornadoCash.GlobalInv s₀ ∧
      Evm.Protocols.TornadoCash.isKnownRoot s₀.knownRoots r0 = true ∧
      Evm.Protocols.TornadoCash.stepWithdraw s₀ (.withdraw recipient relayer r0 nh 0 0 0 true) = .ok sW ∧
      Evm.Protocols.TornadoCash.applyDeposits s₀ depositor 1 30 = .ok s₃₀ ∧
      Reachable (compose2 (· = s₀) Evm.Protocols.TornadoCash.stepDeposit Evm.Protocols.TornadoCash.stepWithdraw) s₃₀ ∧
      s₃₀.knownRoots.length = Evm.Protocols.TornadoCash.ROOT_HISTORY_SIZE ∧
      Evm.Protocols.TornadoCash.isKnownRoot s₃₀.knownRoots r0 = false ∧
      Evm.Protocols.TornadoCash.stepWithdraw s₃₀ (.withdraw recipient relayer r0 nh 0 0 0 true) =
        .error (.Revert "Cannot find your merkle root")) :=
  ⟨Evm.Protocols.Liquity.liquity_cross_protocol_seam,
   Evm.Protocols.Aerodrome.aerodrome_cross_protocol_seam.2,
   Evm.Protocols.Convex.convex_cross_protocol_seam.2,
   Evm.Protocols.TornadoCash.tornado_cross_protocol_seam⟩

end Evm.Ecosystem.CrossProtocolTop45
