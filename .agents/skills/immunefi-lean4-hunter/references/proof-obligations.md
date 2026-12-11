# Immunefi Critical/High Proof-Obligation Catalog (PO-1 .. PO-16)

Every proof obligation below maps directly to historical **Immunefi Critical/High** bug bounty payouts (2021–2026) and real verified bugs. When a subagent attempts to prove the **Soundness Theorem** on a faithful model of the target code, any real bug causes the proof to block at the exact missing guard—immediately yielding a **Counterexample Theorem** (`∃ x, Pre x ∧ ¬ Post x`).

---

## PO-1: Value Conservation & Zero-Cost Extraction
- **Immunefi Precedents**: Balancer (Critical rounding drain, 2023), The Graph (High/Critical rounding, 2024), Yield Protocol (Critical zero-deposit utilization, 2023), ERC-4626 share inflation.
- **What to Prove**:
  ```lean
  -- 1. Round-trip non-profitability
  theorem po1_roundtrip_no_profit (s : Pool) (a : Nat) :
      withdrawAssets (deposit s a) (mintShares s a) ≤ a

  -- 2. Zero-cost non-minting
  theorem po1_no_free_shares (s : Pool) (a : Nat) :
      mintShares s a > 0 → assetsPulled s a > 0

  -- 3. Floor-division superadditivity (aggregate mint/partition ≥ sum of individual claims)
  theorem po1_aggregate_covers_claims (a1 a2 scale price : Nat) (hp : 0 < price) :
      (a1 * scale) / price + (a2 * scale) / price ≤ ((a1 + a2) * scale) / price
  ```
- **Failure Signal**: Rounding in favor of the user (`ceil` on mint/withdraw out, `floor` on burn/deposit in), missing `shares > 0` or `assets > 0` check, or total-supply = 0 division edge case.

---

## PO-2: Solvency & Debt-to-Collateral Invariant
- **Immunefi Precedents**: Aave / Compound / Moonwell (lending margin & self-liquidation), GMX / Synthetix (perp margin/fee accounting), Rysk Lean Gamma (LST depeg payout cap).
- **What to Prove**:
  ```lean
  -- Every exit / borrow / settle transition preserves vault solvency
  theorem po2_transition_preserves_solvency (s : VaultState) (tx : Tx)
      (hSol : Solvent s) (hOk : CanExecute s tx) :
      Solvent (exec s tx)

  -- Liquidation never allows seizing more than debtRepaid * (1 + maxBonus)
  theorem po2_liquidation_seize_bounded (s : VaultState) (repay : Nat) :
      seizedValue s repay ≤ (repay * (BPS + maxBonus)) / BPS
  ```
- **Failure Signal**: Unchecked collateral withdrawal / share transfer path, bad-debt socialization underflow, or missing LST/oracle depeg cap.

---

## PO-3: Accounting Identity & Balance-Delta Completeness
- **Immunefi Precedents**: Polygon ($2M+ lack of balance check / double-spend), Aurora ($6M cross-chain ETH mint), Optimism ($2M infinite money duplication), Synthetix (double-entry-point token), Liminal `FeeManagerV2` (mainnet fee accounting).
- **What to Prove**:
  ```lean
  -- Internal ledger delta matches actual ERC20 balance delta (even when from == to or tokenA == tokenB!)
  theorem po3_balance_delta_exact (s : State) (tx : Tx) :
      actualBalance (exec s tx) - actualBalance s = ledgerDelta s tx

  -- Reserved buckets (withdrawals, pending deposits, fees) never exceed balance
  theorem po3_deposit_isolation (bal part pend fees delta : Nat) :
      avail (bal + delta) part (pend + delta) fees = avail bal part pend fees
  ```
- **Failure Signal**: `from == to` self-transfer inflation, `tokenA == tokenB` double-counted balance delta (e.g., collateral == exercise payment token), or unbacked cross-chain mint.

---

## PO-4: Complete-Surface Access Control & Inheritance Override Completeness
- **Immunefi Precedents**: Wormhole ($10M uninitialized proxy impl / `selfdestruct`), Alchemix (High access-control bypass), Liminal `VaultTimelockController` (6-arg `schedule` bypassing 4-arg delay override) & `ShareManager.grantRole`, Felix `FeUSDZapper.withdrawTokens`.
- **What to Prove**:
  ```lean
  -- Enumerate ALL public/external entry points INCLUDING inherited base functions!
  inductive EntryPoint | fn1 | fn2 | inherited_schedule6 | inherited_grantRole | initialize | upgradeToAndCall

  theorem po4_unprivileged_cannot_reach_critical (s : State) (caller : Addr) (ep : EntryPoint)
      (hUnpriv : ¬ IsAuthorized s caller) :
      ¬ HasCriticalEffect s (exec s caller ep)
  ```
- **Failure Signal**: An inherited overload (e.g. OZ 6-arg `schedule`/`scheduleBatch`, `grantRole`, `initialize` without `_disableInitializers()`) lacks the subclass's custom guard.

---

## PO-5: Timelock, Delay & Multi-Step State-Machine Monotonicity (TOCTOU)
- **Immunefi Precedents**: Governance timelock bypasses, Felix `BaseAdminController.applyPriceFeed` (1d vs 7d delay), Bottlerocket `apiserver` post-lockdown `/exec` TOCTOU, epoch/receipt double-claim.
- **What to Prove**:
  ```lean
  -- Every sensitive execution enforces full minimum delay
  theorem po5_min_delay_enforced (s : State) (op : Op) (now : Nat)
      (hExec : CanExecute s op now) :
      now ≥ op.scheduledAt + minDelay op.kind

  -- Terminal states (Locked / Settled / Redeemed / Cancelled) cannot regress or double-pay
  theorem po5_terminal_state_irreversible (s : State) (tx : Tx)
      (hTerm : IsTerminal s) :
      IsTerminal (exec s tx) ∧ payout s tx = 0
  ```
- **Failure Signal**: Alternate execution path bypasses delay/lock, or stale receipt can be both cancelled and redeemed.

---

## PO-6: Signature, Nonce, Replay & Cross-Domain Binding
- **Immunefi Precedents**: Threshold Network tBTC (Critical tx malleability, 2023), bridge replay, EIP-712 RFQ/permit field-omission bugs.
- **What to Prove**:
  ```lean
  -- Two actions with identical signed digest must agree on ALL economic fields
  theorem po6_digest_binds_all_fields (a1 a2 : Order)
      (hEq : eip712Digest a1 = eip712Digest a2) :
      a1.maker = a2.maker ∧ a1.price = a2.price ∧ a1.fee = a2.fee ∧
      a1.recipient = a2.recipient ∧ a1.deadline = a2.deadline ∧ a1.chainId = a2.chainId

  -- Replay impossibility
  theorem po6_no_replay (s : State) (o : Order) (hOk : CanFill s o) :
      ¬ CanFill (fill s o) o
  ```
- **Failure Signal**: Any economic field (`fee`, `recipient`, `deadline`, `chainId`, `verifyingContract`) omitted from the hash or unchecked on-chain, or missing nonce consumption.

---

## PO-7: Decimal, Precision, Bit-Width Truncation & Overflow Boundaries
- **Immunefi Precedents**: Raydium ($505k CLMM boundary, 2024), `aws-lc` (`uint32_t block_counter` wrap to 0), `s2n-tls` (`u32` truncation / `i32` overflow / `u8` wrap), 6-dec vs 18-dec DeFi scaling bugs.
- **What to Prove**:
  ```lean
  -- Narrowing cast safety (uint256 -> uint128 / uint64 / uint32 / int256)
  theorem po7_narrowing_cast_safe (x : Nat) (hValid : ValidInput x) :
      x < 2 ^ width

  -- Block counter / length limit check covers ALL inputs
  theorem po7_counter_no_wrap (inLen extraLen : Nat) (hCheck : LimitCheck inLen extraLen) :
      1 + (inLen + extraLen + 63) / 64 < 2 ^ 32
  ```
- **Failure Signal**: Unchecked narrowing cast (`uint128(x)`), omitted length term in overflow guard, or decimal mismatch (`10^(18 - d)` underflow when `d > 18`).

---

## PO-8: AMM / CLMM Curve & Tick-Boundary Invariants
- **Immunefi Precedents**: Raydium CLMM ($505k `tickarray_bitmap_extension`, 2024), Balancer ComposableStablePool, Curve StableSwap.
- **What to Prove**:
  ```lean
  -- Pool invariant K or D never decreases on swap
  theorem po8_curve_invariant_monotone (s : Pool) (dx : Nat) (hOk : ValidSwap s dx) :
      curveInvariant (swap s dx) ≥ curveInvariant s

  -- Active liquidity equals net sum of initialized ticks ≤ currentTick
  theorem po8_tick_liquidity_consistent (s : CLMM) (hStep : ValidCross s) :
      activeLiq (crossTick s) = sumTicksBelow (crossTick s)
  ```
- **Failure Signal**: Tick bitmap not validated against tick array, liquidity delta sign flip on cross, or curve invariant decreasing due to rounding.

---

## PO-9: Denominator Positivity & Exit Liveness (Anti-DoS / Anti-Freeze)
- **Immunefi Precedents**: Stacks Clarity VM (Critical DoS via `.expect()`, 2023), Sui (High network halt, 2023), DeFi withdrawal-queue / settlement permanent freeze.
- **What to Prove**:
  ```lean
  -- Every division denominator in settlement/withdrawal is strictly positive
  theorem po9_no_div_by_zero (shortAmount receiving num denom : Nat)
      (hnum : 0 < num) (hdenom : 0 < denom)
      (hScen : receiving < (shortAmount * num) / denom) :
      (receiving * denom) / num < shortAmount

  -- Honest shareholder can always exit
  theorem po9_exit_liveness (s : Vault) (u : Addr) (hPos : shares s u > 0) :
      ∃ tx, CanWithdraw s u tx
  ```
- **Failure Signal**: Unprivileged attacker can drive a denominator to `0`, cause an unbounded loop OOG, or make `completeWithdraw()` permanently revert.

---

## PO-10: ZK Circuit Under-Constrained Soundness
- **Immunefi Precedents**: zkSync (Critical insufficient proof verification, 2024), Zcash Orchard (`assign_advice` vs `copy_advice`), Scroll / Aztec / Circom `<--` without `===`.
- **What to Prove**:
  ```lean
  theorem po10_circuit_sound (w : Witness) (hC : CircuitConstraints w) :
      HonestSpec w
  ```
- **Failure Signal**: Intermediate witness variable or lookup output is unconstrained or only assigned without a copy constraint → flip to `∃ w, CircuitConstraints w ∧ ¬ HonestSpec w` and exhibit the forged witness.

---

## PO-11: Two-Step Async Execution & Free-Option Elimination (Cancel-Before-Fill / Oracle Lag)
- **Precedents**: GMX-Solana (Dec 2026, `$832k` LP extraction via permissionless cancel on pending market orders), async ERC-7540 vault cancel-before-settlement, RFQ / cross-chain intent solver free options, delayed-execution perp oracle latency arbitrage.
- **What to Prove**:
  ```lean
  -- Law IV (NoFreeOption): No pending price-taking commitment can combine
  -- strict MtM upside on favorable move p_good with zero-downside cancel on p_bad.
  theorem po11_no_free_option (mkt : AsyncMarket State Action Price) (attacker : Addr) :
      NoFreeOption mkt attacker
  ```
- **Failure Signal**: Submitter can permissionlessly cancel (or cause revert via balance/allowance revocation or tight slippage) a pending market order / async deposit / async redeem during the keeper execution window without paying a cancel fee/slash or waiting past `minCancelDelay > oracleLatency` → exhibit a concrete `FreeOptionWitness` (`not_noFreeOption_of_witness`).

---

## PO-12: Micro-Step Curve Monotonicity & Split Subadditivity (`Law V`)
- **Precedents**: Balancer V2 ComposableStablePool (Nov 2025, `$128M` micro-`batchSwap` rounding erosion of `D`), Cetus (May 2025, `$223M` `checked_shlw` overflow check), The Graph (2024 Critical rounding split).
- **What to Prove**: `CurveMonotonicity` (`invMetric s' ≥ invMetric s` even on `1 wei` micro-swaps) and `NoSplitAmplification` (`out s a + out (apply s a) b ≤ out s (a + b)`).
- **Failure Signal**: Splitting a swap/mint/burn into `N` dust calls erodes `D`/`K`/`sharePrice` or yields more output than one call.

---

## PO-13: Intra-Block Internal Price Integrity & Mid-Reentrancy View Consistency (`Law VI`)
- **Precedents**: GMX V1 (Jul 2025, `$42M` reentrancy distorting `globalShortAveragePrices`), Curve/Balancer read-only reentrancy (`get_virtual_price`).
- **What to Prove**: `NoIntraBlockPriceDistortion` — single-block permissionless sequences cannot move `internalPrice` beyond `maxBpsDrift`, and mid-reentrancy (`callStack ≠ []`) `view` getters return `safeRefPrice`.
- **Failure Signal**: External callback or single-block flashloan distorts an internal average price or virtual price consumed by mint/redeem/borrow.

---

## PO-14: Complete-Surface Privileged Timelocks & Single-Step Blast Radius (`Law VII`)
- **Precedents**: Drift Protocol (Apr 2026, `$285M` zero-timelock threshold/cap override to `$500T`), Ribbon V2 (Dec 2025, `$2.7M` oracle config update), Liminal 6-arg `schedule` bypass.
- **What to Prove**: Enumerate ALL `external`/`public` entry points (including inherited overloads!) and prove `TimelockEnforced` + `BoundedSingleStepBlastRadius`.
- **Failure Signal**: Any critical parameter/oracle/cap/upgrade entrypoint bypasses `minTimelockDelay`, or a single compromised hot signer/keeper can drain unbounded TVL in one step.

---

## PO-15: Cross-Domain Conservation & Canonical Cryptographic Auth (`Law VIII`)
- **Precedents**: Kelp DAO / LayerZero (Apr 2026, `$292M` unbacked `rsETH` mint), Threshold tBTC (2024 malleability), zkSync (2024 proof verification gap).
- **What to Prove**: `CrossDomainConservation` (`destMinted ≤ srcLockedOrBurned` + rate-limit circuit breaker) and `CanonicalAuthBinding` (unique canonical message binding + permanent consumption).
- **Failure Signal**: Forged/stale cross-chain message or malleable proof/signature mints unbacked assets or replays an action.

---

## PO-16: Liquidation Liveness, Anti-Self-Liquidation & Bad-Debt Isolation (`Law IX`)
- **Precedents**: Dust-position unliquidatable DoS, self-liquidation bonus extraction, cross-protocol bad-debt contagion (Kelp `rsETH` → Aave).
- **What to Prove**: `LiquidationLiveness` (succeeding permissionless liquidation with `profit ≥ 0` whenever `HF < 1`), `NoSelfLiquidationProfit`, and `BadDebtIsolation`.
- **Failure Signal**: An unhealthy position reverts on liquidation (dust, div-by-zero, OOG, reentrancy lock), self-liquidation nets profit, or one collapsed collateral breaks solvency of unrelated markets.

---

## PO-17: Authority Confinement, Calldata Injection & Multicall Safety (`Law X`)
- **Precedents**: Li.Fi (`$11.6M`), Transit Swap (`$23M`), ParaSwap/Socket approval drains, Thirdweb ERC-2771 + `multicall` spoofing, `msg.value` multicall double-spend, Cashio (`$52M`) unvalidated CPI program ID, duplicate mutable account aliasing.
- **What to Prove**: `CallTargetSafe` / `CpiAuthorityConfinement`, `MulticallValueConservation`, `NoErc2771MulticallSpoof`, and `NoMutableAccountAliasing`.
- **Failure Signal**: Any contract holding user approvals or vault authority executes user-supplied `(target, calldata)` / unvalidated CPI, reuses `msg.value` in a multicall loop, or doubles balances on `src == dst`.

---

## PO-18: Multi-Block Oracle Integrity, Circuit-Breaker Bounds & Realized Collateral (`Law XI`)
- **Precedents**: Mango Markets (`$114M` multi-block thin-market uPnL borrow), BonqDAO (`$120M`), LUNA Chainlink `minAnswer` clamp (Blizz/Venus), SVB USDC `$0.87` hardcoded `1:1` peg, L2 Sequencer downtime stale price.
- **What to Prove**: `OracleFeedSound` (staleness + `minAnswer < price < maxAnswer` + L2 sequencer uptime/grace), `NoHardcodedPegOvervaluation`, and `NoUnrealizedPnlBorrow`.
- **Failure Signal**: Missing `minAnswer`/`maxAnswer`/`updatedAt`/sequencer check, hardcoded `1:1` valuation for depeggable assets, or borrowing against unrealized PnL.

---

## PO-19: CLMM Tick Involution, Bit-Shift Overflow & Empty-Pool Resilience (`Law XII`)
- **Precedents**: Cetus (`$223M`, `checked_shlw` wrong bitmask), KyberSwap Elastic (`$48.8M`, double tick-crossing phantom liquidity), Sonne Finance (`$20M`) & Hundred Finance (`$7.4M`) empty-market donation inflation.
- **What to Prove**: `TickCrossingInvolution`, `BitShiftNoSilentWrap`, and `EmptyStateDonationResilient`.
- **Failure Signal**: Crossing a tick right then left changes active liquidity, a checked shift/downcast wraps silently, or an empty (`totalSupply == 0`) vault/market rounds honest deposits to `0` shares.

---

## PO-20: Reward Index Checkpointing, Discrete Yield Sandwich & Gov Snapshots (`Law XIII`)
- **Precedents**: Penpie (`$27M`), Harvest (`$34M`), missing `updateReward()` on ERC-20 `transfer`, Beanstalk (`$182M` live-balance flashloan vote), Tornado Cash (`CREATE2` metamorphic proposal).
- **What to Prove**: `TransferCheckpointsRewards`, `NoDiscreteRewardSandwich`, and `GovSnapshotAndCodehashPinned` / `GovSnapshotPastSlot`.
- **Failure Signal**: Zero-time share transfer increases combined claimable rewards, single-block deposit-harvest-withdraw captures pre-existing yield, or governance reads current-block balance / unpinned target codehash.

---

## PO-21: VM Storage-Slot Unity, TSTORE Hygiene, Double-Entrypoint & Blacklist Isolation (`Law XIV`)
- **Precedents**: Curve/Vyper (`$70M` `@nonreentrant` slot mismatch), Compound/TrueUSD double-entrypoint `sweepToken`, USDC/USDT blacklist DoS on batch/FIFO queues, Solana closed-account revival & Token-2022 `PermanentDelegate`/`TransferFee`.
- **What to Prove**: `ReentrancySlotUnified`, `NoDoubleEntrypointSweep`, `BlacklistIsolatedLiveness`, `ClosedAccountZeroed`, `Token2022ExtensionSafe`.
- **Failure Signal**: Divergent reentrancy slots, stale `TSTORE`, sweepable reserve alias, single blacklisted recipient bricking honest users, or unguarded Token-2022 extensions.

---

## Strict Triager Pre-Report Gate (Mandatory)
Before reporting ANY finding as Critical/High, confirm: (1) full upstream call-path reachability, (2) strictly positive attacker EV after gas/CU/MEV with genuine amplification (reject `< 2 wei` unprofitable dust), and (3) absence of live on-chain timelocks/mitigations.
