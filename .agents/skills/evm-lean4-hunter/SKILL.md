---
name: evm-lean4-hunter
description: Machine-code-first Lean 4 formal verification and bug-hunting workflow for the EVM ecosystem (Solidity, Vyper, Yul, ERC-20/ERC-4626, Proxies, EVM Bytecode & Hardforks). Enforces that ALL EVM analyses and subagents build directly on top of the `/home/pgi/trading/audits/byte_verified/eth/lean` Lean 4 foundation (`Evm.Hardforks`, `Evm.Vm.*`, `Evm.Runtime.*`), using content-addressed `VerifiedCodeSpec` theorem reuse, adversarial `WorldState` + `CALL`/`DELEGATECALL`/`STATICCALL` frame splitting, and wrapper-free Assume-Guarantee Global Composition. Use whenever auditing, modeling, or hunting Critical/High bugs in any EVM DeFi protocol, LST/LRT, Lending market, or EVM core runtime/VM.
---

# EVM Ground-Up Lean 4 Bug Hunter (`evm-lean4-hunter`)

## Mandatory Ground-Up Foundation (Non-Negotiable)

**ALL EVM formal analyses, protocol models, and subagent proofs MUST be built inside `/home/pgi/trading/audits/byte_verified/eth/lean/`** and directly import our machine-checked foundation:

- **Hardforks & EIPs**: `Evm.Hardforks` (`Hardfork.frontier`..`prague`, `HardforkConfig`: EIP-3855 `PUSH0`, EIP-1153 `TLOAD`/`TSTORE`, EIP-6780 `SELFDESTRUCT`, EIP-7702 EOA code delegation)
- **EVM 256-Bit Machine-Code ISA & VM**: `Evm.Vm.Types`, `Evm.Vm.Opcode`, `Evm.Vm.Memory`, `Evm.Vm.Semantics`, `Evm.Vm.Proofs`
- **EVM Runtime & Composition**: `Evm.Runtime.State`, `Evm.Runtime.Calls`, `Evm.Runtime.Composition`
- **Token Standards & First-Principles Ecosystem**: `Evm.Protocols.Erc20`, `Evm.Protocols.TokenRiskProfile`, `Evm.Ecosystem.FirstPrinciples`, `Evm.Ecosystem.CrossProtocol`

> **Root Project**: `/home/pgi/trading/audits/byte_verified/eth/lean/` (`~/.elan/bin/lake build`, Lean 4.36.0, pure core, 0 Mathlib)
> **Protocol Proof Directory**: `/home/pgi/trading/audits/byte_verified/eth/lean/Evm/Protocols/<Proto>/`
> **Proof Obligation Catalog**: `references/evm-proof-obligations.md`

---

## Core Philosophy: Machine-Code-Grounded High-Sufficiency Verification

1. **Zero Compiler-Version Blind Faith (Bytecode & Hardfork Grounding)**:
   - Never assume Solidity `>=0.8.0` arithmetic is checked without verifying `unchecked { ... }` blocks, inline `assembly { ... }` (Yul), and silent `uint128(x)` / `uint96(x)` / `int256(x)` downcasts!
   - Every model MUST explicitly pin its target `HardforkConfig` (`HardforkConfig.shanghai`, `cancun`, `prague`, or custom L2 fork config).
   - Shared on-chain external call targets (e.g., `WETH`, `stETH`, `wstETH`, `USDC`, `ChainlinkAggregator`) MUST be modeled as `VerifiedCodeSpec` / `CallSpec` pinned to `(codeDigest, HardforkConfig)` and reused via `Evm.Vm.Proofs.verified_spec_reusable`.
   - For high-risk hot paths (math kernels, `unchecked` loops, Yul assembly, downcast guards), refine or counterexample-check the actual EVM opcode sequence directly in `Evm.Vm.Semantics`.

2. **No Artificial Wrappers in `Global.lean` (Anti-Masking Rule)**:
   - `Evm.Runtime.compose2` / `compose4` / `compose6_inductive_invariant` MUST compose the **raw** protocol subsystems directly.
   - NEVER wrap a subsystem in an invented `if checkInv s' then .ok s' else .error ...` guard to make composition pass. If composition blocks on a branch, inspect the exact Solidity/EVM seam — either the contract genuinely enforces that check (prove it inside the subsystem) or you just uncovered a cross-function / cross-protocol vulnerability.

3. **Adversarial Multi-Account `WorldState` (Anti-Tautology Rule)**:
   - NEVER use a tautological `attackerStolen : Nat` field that no transition increments.
   - Model real `Evm.Runtime.WorldState` accounts (`Address → AccountState`), real ERC-20 balances/allowances/shares, and an arbitrary attacker who can call ANY `external`/`public` function with arbitrary calldata, flashloans, self-transfers (`from == to`), delegatecall proxies, or EIP-7702 delegated EOAs.
   - Target invariants MUST instantiate the **14 Universal First-Principles Laws** in `Evm.Ecosystem.FirstPrinciples` (including `Evm.Ecosystem.ExtendedLaws` and `Evm.Ecosystem.FrontierLaws`):
     1. **`NoRiskFreeExtraction`** (Law I): under fixed external prices, no finite permissionless action sequence increases `netValue attacker`.
     2. **`GlobalVaultSolvency`** (Law II): `actualVaultBal s v ≥ vaultLiabilities s v` in every reachable state.
     3. **`VaultLiveness`** (Law III): every user with `maturedClaim > 0` in an unpaused state has a succeeding permissionless exit delivering `≥ maturedClaim`.
     4. **`NoFreeOption`** (Law IV): in any two-step async execution protocol (keeper market orders, async ERC-7540 deposits/redeems, RFQ/intents, delayed oracle vaults), no pending price-taking commitment combines strict MtM upside on `p_good` with a permissionless zero-downside cancel on `p_bad`.
     5. **`CurveMonotonicity` & `NoSplitAmplification`** (Law V): micro-step invariant non-erosion (`D(s') ≥ D(s)`, `K(s') ≥ K(s)`) and split subadditivity (`out(a) + out(b) ≤ out(a + b)`).
     6. **`NoIntraBlockPriceDistortion`** (Law VI): single-block permissionless actions cannot distort protocol-derived internal pricing metrics beyond `maxBpsDrift`, and mid-reentrancy (`callStack ≠ []`) `view` prices match `safeRefPrice`.
     7. **`TimelockEnforced` & `BoundedSingleStepBlastRadius`** (Law VII): EVERY critical privileged parameter/upgrade entry point (including inherited overloads!) enforces `minTimelockDelay`, and single-step outflows obey an on-chain circuit breaker.
     8. **`CrossDomainConservation` & `CanonicalAuthBinding`** (Law VIII): destination mints never exceed source locks/burns, and cryptographic auth binds all economic fields canonically with single-use consumption.
     9. **`LiquidationLiveness`, `NoSelfLiquidationProfit`, `BadDebtIsolation`** (Law IX): unhealthy positions remain permissionlessly liquidatable with non-negative incentive, self-liquidation is non-profitable, and isolated collateral shocks cannot break unrelated markets.
     10. **`AuthorityConfinement`** (Law X): no arbitrary `(target, calldata)` on contracts holding user approvals/vaults (`Li.Fi $11.6M`, `Transit $23M`), no `msg.value` multicall double-spend, no ERC-2771 + `multicall` spoofing (`Thirdweb`), and `_disableInitializers()` on proxy impls.
     11. **`OracleIntegrity`** (Law XI): staleness, Chainlink `minAnswer`/`maxAnswer` bounds (LUNA clamp), L2 sequencer uptime + grace, no hardcoded `1:1` peg on depeggable assets, and no unrealized thin-market PnL borrowing (`Mango $114M`).
     12. **`BoundaryAndBitSafety`** (Law XII): CLMM tick-crossing involution (`KyberSwap Elastic $48.8M`), zero silent bit-shift/narrowing wrap (`Cetus $223M`), and empty-pool (`totalSupply == 0`) first-depositor resilience (`Sonne $20M`).
     13. **`RewardAndGovSnapshot`** (Law XIII): ERC-20 `transfer`/`mint`/`burn` checkpoints rewards, discrete yield resists 1-block sandwiching (`Penpie $27M`), governance uses past-block snapshots (`Beanstalk $182M`) and codehash-pinned targets (`Tornado Cash`).
     14. **`VmStorageAndTokenSafety`** (Law XIV): unified reentrancy storage slot (`Curve/Vyper $70M`), clean EIP-1153 `TSTORE` reset, no double-entrypoint `sweepToken` (`TrueUSD`), and blacklist-isolated batch/queue liveness (`USDC`/`USDT`).

4. **Intra-Step External Call Reentrancy & Read-Only Reentrancy Frame Splitting**:
   - Any function performing an external `CALL` (`transfer`, `transferFrom`, ETH `.call{value: ...}`, ERC-777/ERC-721/ERC-1155 hooks, flashloan/liquidation/swap callbacks) MUST be split into:
     - `enter_*`: runs pre-call validation & state updates, pushes a `CallFrame` onto `callStack` (modeling live transient/storage locks and snapshot rollback on revert).
     - Arbitrary interleaved actions (including reentering the same contract, another contract, OR a `view` function reading stale state — read-only reentrancy!).
     - `resume_*`: pops the `CallFrame` and completes post-call accounting.

5. **1:1 Verbatim Line-by-Line Translation**:
   - Do NOT abstract security checks into booleans (e.g., `isHealthy : Bool`).
   - Translate exact Solidity/Yul expressions (`mulDivDown`/`mulDivUp`, Ray/Wad `1e27`/`1e18` fixed-point rounding, `unchecked` ops, `uint128` casts, `msg.sender`, `delegatecall`, `TLOAD`/`TSTORE`) line-by-line with `file:line` annotations.

6. **Mandatory Entry-Point Completeness Gate (Anti-Omission Rule)**:
   - Before writing `Global.lean` or claiming any protocol is verified, enumerate **EVERY** `external`/`public` function (including inherited base-contract overloads!) across all in-scope contracts.
   - Any function touching **funds, order creation/execution/cancellation, async ERC-7540 requests/cancels, oracle/NAV updates, liquidations, privileged parameter changes, or cross-chain message receipt** MUST be translated into the model OR explicitly documented as `MODEL_GAP` / `OUT_OF_SCOPE` in the header. Never mark a protocol "verified" if an entire OrderHandler / PositionRouter / AsyncOrderModule / Cancel path is omitted!

---

## 5-Stage Execution Workflow

### Stage 0 — Live Scope, Verified Source & Deployment Pre-Filter (Mandatory)
1. Confirm official scope and live Ethereum/L2 mainnet deployment addresses (including proxy implementation slots).
2. Retrieve verified open-source Solidity/Vyper source code (official GitHub repo or Etherscan verified source) and check compiler version, optimizer settings, and target hardfork (`cancun`/`prague`).
3. Check known issues / recent governance proposals / open PRs to avoid duplicates.

### Stage 1 — Define `evm-lean-auditor` & Build Shared Protocol State
1. Define a write-enabled subagent `evm-lean-auditor` (`EnableWriteTools: true`, **`EnableSubagentTools: false`** to prevent nested 429 bursts and `.lake/build` lock contention).
   - Its system prompt MUST mandate: all files go in `/home/pgi/trading/audits/byte_verified/eth/lean/Evm/Protocols/<Proto>/`, import `Evm.Hardforks`, `Evm.Vm.*`, and `Evm.Runtime.*`, and compile with `~/.elan/bin/lake build` (0 errors, 0 warnings, 0 `sorry`, 0 custom axioms).
2. Create `/home/pgi/trading/audits/byte_verified/eth/lean/Evm/Protocols/<Proto>/Global.lean` (or `Shared.lean` + `SubA..D.lean` + `Global.lean` for large multi-contract suites).
3. Partition large protocols **flatly** into **2 to 6 disjoint subsystems** (`SubA`..`SubF`).

### Stage 2 — Phase 1: Flat Parallel `evm-lean-auditor` Subagents
Each subagent MUST:
1. Read its assigned Solidity/Vyper/Yul files line-by-line.
2. Translate the highest-risk functions verbatim into `/home/pgi/trading/audits/byte_verified/eth/lean/Evm/Protocols/<Proto>/`, checking every proof obligation in `references/evm-proof-obligations.md` (`EPO-1`..`EPO-19`) and applying the Strict Triager Pre-Report Gate.
3. Keep proofs fast (**Mandatory Resource Hygiene**):
   - **Hard File Size Cap**: Keep each `.lean` file **≤ 600 lines**.
   - **No Repeated `by decide` on Heavy `2^256` Step Functions**: Evaluate concrete counterexamples via a single compact `Bool` check or direct small-scale arithmetic.
   - **15s Build Circuit-Breaker**: If `lake build <Module>` takes > 15s, stop and split the module or simplify tactics immediately.
4. Build inside `/home/pgi/trading/audits/byte_verified/eth/lean`:
   ```bash
   cd /home/pgi/trading/audits/byte_verified/eth/lean && ~/.elan/bin/lake build Evm.Protocols.<Proto>.Global
   ```
   Confirm **0 errors, 0 warnings, 0 `sorry`, 0 custom axioms**.

### Stage 3 — Phase 2: Wrapper-Free Global Composition (`Global.lean`) & Caller Specs (`CallSpec.lean`)
1. Compose raw subsystems via `Evm.Runtime.compose2_inductive_invariant` / `compose4_inductive_invariant` / `compose6_inductive_invariant` (**zero artificial wrapper guards**).
2. Create `/home/pgi/trading/audits/byte_verified/eth/lean/Evm/Protocols/<Proto>/CallSpec.lean` exporting caller-facing Hoare-triple theorems (Postcondition + Frame Condition + Reentrancy/Read-Only Reentrancy boundary + pinned `HardforkConfig`) so downstream protocols (e.g. Aave V3 / Morpho Blue holding `stETH`/`wstETH`/`wBETH`) can compose these proofs directly.
3. Classify which `Evm.Protocols.TokenRisk.RiskTier` (`tier0Safe`..`tier4RebasingOrUpgradeable`) tokens/markets are safe vs. **AT RISK** under `<Proto>`.
4. Compose all audited protocols in `/home/pgi/trading/audits/byte_verified/eth/lean/Evm/Ecosystem/CrossProtocol.lean` against `Evm.Ecosystem.FirstPrinciples` to detect cross-protocol errors!

### Stage 4 — Mainnet Verification, Value-at-Risk & Defensive Reporting
1. Cross-check any blocked proof / counterexample against live mainnet parameters (oracle configs, LTV/LLTV, caps, timelocks, TVL).
2. Defensive research output only — identify root causes, formal counterexamples, and concrete mitigations; never generate weaponized mainnet exploit scripts.
