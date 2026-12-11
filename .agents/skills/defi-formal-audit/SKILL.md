---
name: defi-formal-audit
description: >-
  Repeatable 5-stage smart contract security and formal verification audit workflow
  for DeFi protocols (Foundry fuzzing, Halmos SMT/Z3 symbolic execution, and optional
  Lean 4 / algebraic escalation for non-linear math). Use this skill whenever the user
  asks to audit a Solidity/DeFi protocol, hunt for whitehat bugs (Cantina/Immunefi/Sherlock),
  extract protocol invariants, or formally verify smart contract math and accounting.
---

# DeFi Formal Audit Skill

A repeatable, defensive 5-stage pipeline for auditing open-source Solidity DeFi protocols locally using **Foundry** (property fuzzing), **Halmos** (exhaustive SMT/Z3 symbolic verification), and targeted algebraic/Lean 4 escalation for complex non-linear math.

> **Scope & Safety**: Strictly for defensive auditing, invariant verification, and responsible whitehat disclosure (e.g., Cantina, Immunefi, Sherlock). Never build weaponized exploit scripts against live user funds; produce reproducible local Foundry/Halmos counterexamples and remediation advice.

---

## Prerequisites

Verify local tools before starting:
- `forge` (Foundry) for compilation and `testFuzz_*` / `invariant_*` tests.
- `halmos` (`uv tool install halmos`) for `check_*` exhaustive symbolic verification.

---

## 5-Stage Audit Workflow

### Stage 1: Protocol Reconnaissance & Risk Surface Mapping
1. Clone or locate the target protocol under `audits/<protocol-name>/`.
2. Run [map_protocol.sh](./scripts/map_protocol.sh) against the target repo:
   ```bash
   bash .agents/skills/defi-formal-audit/scripts/map_protocol.sh audits/<protocol-name>
   ```
3. Identify the top 3–5 highest-risk core contracts (accounting singletons, swap/pricing math, ERC-4626 vaults, flash-accounting/transient storage, hooks, oracle/liquidation engines) rather than peripheral routers or tests.

### Stage 2: Protocol-Specific Invariant Extraction
Read the selected core contracts and consult [invariant_checklist.md](./references/invariant_checklist.md). For each core contract, write down **5–10 falsifiable mathematical invariants** covering:
- **Conservation & Solvency** (e.g., sum of deltas == 0; assets >= liabilities; no free output for zero input).
- **Rounding Direction** (protocol/pool must ALWAYS round in its own favor: round UP on inputs/debts/mint-costs, round DOWN on outputs/withdrawals/seizures).
- **Bit-Packing & Assembly Equivalence** (packed `int128`/`uint160`/`Slot0` bit-twiddling matches exact reference arithmetic across `min`/`max`/`-1`/`0`).
- **State-Machine & Reentrancy Boundaries** (monotonicity of prices/indices, zero-liquidity/empty-pool edge cases, hook return-delta constraints).

### Stage 3: Dual-Pass Audit Harness (`test/audit/`)
Build **two complementary harnesses** (Pass 1 catches arithmetic/assembly bugs in seconds; Pass 2 catches multi-step accounting, depeg, and rounding-drift exploits where real high-severity bounties live):

1. **Pass 1 — Stateless Math & Assembly (`test/audit/<Name>FormalAudit.t.sol`)**:
   - **`testFuzz_*` functions**: Randomized fuzzing over core math (`computeSwapStep`, `mulDiv`, `exp2`, rate encoding) with realistic `bound(...)` constraints.
   - **`check_*` functions**: Exhaustive Halmos symbolic proofs over pure math, assembly helpers, rounding bounds, and bit-packing conservation (use simple `if (...) return;` preconditions for clean SMT solving).
2. **Pass 2 — Stateful Multi-Actor Invariant Fuzzing (`test/audit/<Name>StatefulAudit.t.sol`)**:
   - Follow [StatefulInvariantTemplate.t.sol](./examples/StatefulInvariantTemplate.t.sol).
   - Build a `Handler` contract with **3+ actors** and bounded `action_*` functions covering deposits, withdrawals, transfers, swaps, rate/oracle shocks (including negative yield / depegs), direct token donations, and `vm.warp(...)`.
   - Maintain independent **Ghost Variables** (`ghostTotalDeposited`, `ghostTotalClaimed`, etc.) and register `targetContract(address(handler))` in `setUp()`.
   - Assert protocol-wide **`invariant_*` properties** (solvency: `liabilities <= actualAssets`, supply conservation, monotonic yield/index accrual, no rounding-drift extraction across 50-step sequences).

### Stage 4: Execute, Triage & Escalate
> **Fast Compilation Tip**: Large DeFi repos often enable `via_ir = true` and have 100+ test files. Scope compilation strictly to core libraries + `test/audit` (with `ast = true` in `foundry.toml`) so builds finish in ~1–2 seconds instead of minutes:
1. Run Pass 1 Foundry fuzzing + Pass 2 Stateful invariant fuzzing:
   ```bash
   FOUNDRY_TEST=test/audit FOUNDRY_VIA_IR=false forge test --skip "src/test/**" --fuzz-runs 2000 -vv
   ```
2. Run Pass 1 Halmos symbolic execution (add `--function check_` so Halmos only runs stateless `check_*` theorems while Foundry runs `invariant_*`; prefer `--solver yices` for fast bit-packing/fraction proofs, or `z3` as fallback):
   ```bash
   FOUNDRY_TEST=test/audit FOUNDRY_VIA_IR=false halmos --contract <Name>FormalAudit --function check_ --solver yices --solver-timeout-assertion 30000 --statistics
   ```
3. **Triage every failure**:
   - **Real Counterexample**: Reproduce in a concrete `test_PoC_*` unit test, verify whether preconditions are reachable through public entrypoints, classify severity, and draft a minimal fix.
   - **Precondition Gap**: Tighten the invariant's domain to match actual contract entrypoints (e.g., `feePips < MAX_SWAP_FEE` for exact-out) and re-verify.
   - **Z3 Timeout on Non-Linear Math**: Isolate the exact formula (e.g., high-degree curve, fixed-point exp/ln, multi-block rounding drift) and verify via high-precision Python/Z3 algebraic simplification or a Lean 4 model (`solidcore` / standalone Lean 4 theorem).

### Stage 5: Audit Artifact Output
Write a concise report to `audits/<protocol-name>/AUDIT_REPORT.md` containing:
- Commit hash & contracts audited
- Table of all invariants tested (`PASS` / `FAIL` / `TIMEOUT` across Foundry & Halmos)
- Any confirmed counterexamples (with concrete inputs, root cause, reachability, and fix)
- Remaining unverified/high-risk areas for the next audit pass
