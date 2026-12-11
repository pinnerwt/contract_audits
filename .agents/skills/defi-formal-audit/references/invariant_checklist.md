# DeFi Formal Audit Invariant Checklist

Use this checklist in Stage 2 to systematically derive protocol-specific invariants before writing Foundry (`testFuzz_*`) and Halmos (`check_*`) harnesses.

## 1. AMM / DEX Core Math (Uniswap V3/V4, Curve, Balancer)
- **No Free Output**: If `amountOut > 0`, then `amountIn > 0` (must hold at dust sizes `1 wei` and extreme `sqrtPrice` bounds).
- **Input/Output Caps**:
  - Exact-in: `amountIn + feeAmount <= |amountSpecified|`.
  - Exact-out: `amountOut <= amountSpecified`.
- **Price Monotonicity**: Swap direction strictly bounds `sqrtPriceNext` between `sqrtPriceCurrent` and `sqrtPriceTarget`.
- **Rounding Favors Pool**:
  - Computing required input (`getAmount*Delta(..., roundUp=true)`) rounds UP.
  - Computing user output (`getAmount*Delta(..., roundUp=false)`) rounds DOWN.
  - Fee calculation (`mulDivRoundingUp`) rounds UP (non-zero when `fee > 0 && amountIn > 0`).
- **Round-Trip Non-Inflation**: Swapping `X -> Y -> X` (even at `fee = 0`) never yields `X_out > X_in`.

## 2. Flash Accounting, Transient Storage & Hooks (Uniswap V4, Balancer V3, Euler V2)
- **Zero-Delta Conservation**: At the end of `unlock()` / `batch()`, every touched currency delta must be `0`, and `nonzeroDeltaCount == 0`.
- **Signed Packing Integrity**: Packed `int128`/`int256` types (`BalanceDelta`, `BeforeSwapDelta`) satisfy `(a + b) - b == a` with no sign-extension bleed between upper and lower 128 bits.
- **Hook Return-Delta Accounting**: Hook deltas cannot create unbacked credits or bypass protocol fee / solvency checks.
- **Reentrancy / Nested Unlock**: Nested calls cannot overwrite or prematurely clear transient storage locks.

## 3. Vaults & ERC-4626 / Share Accounting
- **No Share Inflation (First-Depositor Attack)**: `deposit(assets)` followed immediately by `redeem(shares)` satisfies `assets_out <= assets_in`, even when `totalSupply == 0` or after direct token donation to the vault.
- **Preview Consistency**: `previewDeposit(a) <= deposit(a)` (or exact), `previewRedeem(s) <= redeem(s)`, `previewWithdraw(a) >= withdraw(a)`.
- **Rounding Direction**: `convertToShares` rounds DOWN on deposit/mint-check, UP on withdraw; `convertToAssets` rounds DOWN on redeem, UP on mint.

## 4. Lending, Oracles & Liquidations
- **Interest Monotonicity**: `borrowIndex` and `exchangeRate` are monotonically non-decreasing across blocks; `accrueInterest()` called in 1 big step vs. N small steps does not under-accrue.
- **Liquidation Self-Lock / Bad Debt**: Check whether `cTokenBorrowed == cTokenCollateral` triggers reentrancy lock (`nonReentrant`) or whether seized collateral can be redeemed against `getCash()`.
- **Oracle Bounds**: Stale timestamp, zero price, negative Chainlink answer, or decimal scaling mismatch (`36 - decimals`).

## 5. Low-Level Assembly & Fixed-Point Arithmetic
- **Equivalence to Spec**: Every branchless assembly helper (`xor`/`mul`/`sar`/`signextend`) must be proven symbolically equivalent to its readable reference specification via Halmos `check_*`.
- **Phantom Overflow & Ceiling Bounds**: `mulDivRoundingUp(a, b, d) * d >= a * b` and `(q - 1) * d < a * b` for all non-zero products.

## 6. Two-Step Async Execution & Free-Option Elimination (Perps, ERC-7540 Vaults, RFQs, Intents)
- **No Cancel-Before-Fill Free Option**: Price-taking pending commitments (market orders, async deposits/withdrawals priced at future keeper oracle execution) MUST NOT be permissionlessly cancellable by the submitter during the keeper execution window without a non-refundable penalty ≥ option value / spread (or `minCancelDelay > oracleLatency`).
- **Market vs. Limit Asymmetry**: Cancel permissions for resting Limit/Stop orders MUST be strictly separated from MarketIncrease / MarketDecrease / MarketSwap orders (e.g., GMX-Solana Dec 2026 `$832k` market-order cancel loophole).
- **Oracle Lag / Cross-Venue Cherry-Picking**: Verify whether an attacker observing external CEX spot movement between `submit(t₀)` and `execute(t₁)` can selectively let favorable orders fill at lagging `P_oracle(t₁)` while aborting unfavorable orders via `cancel()`, slippage bounds (`minOutputAmount` / `acceptablePrice`), or balance withdrawal (`approve(0)` / transferring escrow out before fill).

## 7. Micro-Step Curve Monotonicity & Split Subadditivity (`Law V`)
- **Micro-Swap Non-Erosion**: Repeated `1 wei` or boundary `batchSwap` calls MUST NEVER decrease pool invariant `D`/`K` or depress BPT/share price (Balancer V2 `$128M`, Cetus `$223M`).
- **Split Subadditivity**: Executing `a` then `b` MUST yield `≤` executing `a + b` in one call.

## 8. Intra-Block Price Integrity & Read-Only Reentrancy (`Law VI`)
- **Single-Block Price Resilience**: Flashloans, open/close loops, or donations MUST NOT distort internal pricing indices (`globalShortAveragePrices`, `virtualPrice`, `sharePrice`) within one block (GMX V1 `$42M`).
- **Mid-Reentrancy View Consistency**: All `view` valuation getters read during external callbacks MUST return uncorrupted state.

## 9. Privileged Timelocks, Blast Radius & Entry-Point Completeness (`Law VII`)
- **Entry-Point Completeness Gate**: Enumerate EVERY `external`/`public` function (including inherited overloads) before claiming coverage.
- **Timelock & Rate-Limit Caps**: All oracle, cap, multisig-threshold, and upgrade paths enforce `minDelay`, and single-step/per-epoch outflows obey hard circuit-breaker caps (Drift `$285M`, Ribbon `$2.7M`).

## 10. Cross-Chain Conservation & Liquidation Liveness (`Laws VIII–IX`)
- **Cross-Chain Mint ≤ Source Lock/Burn**: Destination mints enforce canonical message auth (low-`s`, full field binding, replay protection) and independent hourly rate limits (Kelp DAO `$292M`, Threshold tBTC).
- **Liquidation Liveness & Isolation**: Every `HF < 1` position (including dust) can be liquidated with non-negative incentive, self-liquidation is non-profitable, and isolated collateral collapse cannot corrupt unrelated markets.

## 11. Authority Confinement & Multicall Safety (Law X)
- **No Confused Deputy**: Contracts holding user ERC-20 approvals or vault custody must never execute unwhitelisted `(target, calldata)` or unvalidated CPI program IDs (`Li.Fi`, `Transit Swap`, `Cashio`).
- **Multicall Hygiene**: `payable multicall` must never reuse `msg.value`; `multicall(delegatecall)` must never combine with ERC-2771 `_msgSender()`; dual-account ops must enforce `src != dst` (or conserve sum).

## 12. Multi-Block Oracle Integrity (Law XI)
- **Feed Completeness**: Verify `minAnswer < price < maxAnswer` (Chainlink clamp), `now - updatedAt <= heartbeat`, L2 sequencer uptime + grace period, no hardcoded `1:1` peg on depeggable assets, and no borrowing against unrealized thin-market PnL (`Mango`).

## 13. Boundary & Bit-Width Safety (Law XII)
- **CLMM & Arithmetic**: Crossing a tick right then left must restore active liquidity (`KyberSwap Elastic`); bit-shifts and downcasts must never silently wrap (`Cetus`); empty (`totalSupply == 0`) pools must resist first-depositor donation inflation (`Sonne`/`Hundred`).

## 14. Reward Checkpointing & Governance Snapshots (Law XIII)
- **Yield & Governance**: Share transfers must checkpoint reward indices for both parties; discrete `harvest()`/`distribute()` must resist 1-block sandwiching (`Penpie`/`Harvest`); governance must use past-block snapshots (`Beanstalk`) and codehash-pinned targets (`Tornado Cash`).

## 15. VM Storage, Double-Entrypoint & Blacklist Isolation (Law XIV)
- **Low-Level & Weird Tokens**: Verify unified reentrancy slots (`Curve/Vyper`), clean `TSTORE` teardown, no double-entrypoint `sweepToken` (`TrueUSD`), blacklist-isolated batch/queue liveness (`USDC`/`USDT`), Solana closed-account zeroing, and Token-2022 extension rejection (`PermanentDelegate`/`TransferFee`).
- **Strict Triager Pre-Report Gate**: Verify reachability, positive post-gas/MEV attacker EV with real amplification, and live on-chain mitigations before escalating any finding to Critical/High.
