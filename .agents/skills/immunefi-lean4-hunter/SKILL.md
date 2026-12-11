---
name: immunefi-lean4-hunter
description: True Lean-First Immunefi Critical/High bug-hunting workflow (v3.2) using Lean 4 EVM-256 / Yul semantics (`EvmYulCore.lean`), flat 4-to-6-way parallel write-enabled `lean-auditor` subagents (no nested subagents to avoid 429 & `.lake/build` lock contention), 4 strict proof-sufficiency rules (no artificial Global wrappers, adversarial multi-account ledger, intra-step reentrancy frame splitting, and 1:1 verbatim line-by-line translation), plus Assume-Guarantee Global Composition (`compose4`/`compose5`/`compose6_inductive_invariant`). Use whenever auditing a DeFi, L2/Bridge, Governance, or ZK protocol for Immunefi/Cantina/Sherlock bounties or audit competitions.
---

# Immunefi Lean 4 Proof-Driven Bug Hunter (v3.2 — Flat N-Way High-Sufficiency Lean-First + Global Composition)

## Core Philosophy: High-Sufficiency Lean-First Verification
v3.0 introduced write-enabled `lean-auditor` subagents and `compose4_inductive_invariant`. **v3.1 closes the 3 proof-sufficiency gaps** identified in v3.0:
1. **No Artificial Wrappers in `Global.lean` (Anti-Masking Rule)**:
   `compose4` MUST compose the raw `subA`, `subB`, `subC`, `subD` directly. NEVER wrap a subsystem in an invented `if checkInv g' then .ok g' else .error ...` guard to make `compose4_inductive_invariant` pass! If composition blocks, inspect the exact Solidity seam — either Solidity really enforces that check (prove it in the subsystem) or you just found a cross-subsystem 0-day.
2. **Adversarial Multi-Account Ledger (Anti-Tautology Rule)**:
   NEVER use a tautological `attackerStolenBal : Nat` field that no step increments. Model real accounts (`Actor := victim | protocol | vault | pool | attacker`), real token/ETH ledgers (`bal : Actor → Token → Nat`, `shares : Actor → Nat`, `allow : Actor → Actor → Token → Nat`), and let `attacker` invoke EVERY `external`/`public` function with arbitrary inputs. The target invariant is real economic conservation (`attacker_net_value ≤ initial_attacker_value`, `actualBal ≥ sum_liabilities`, `share_price` non-dilutable).
3. **Intra-Step Reentrancy via Call-Frame Splitting**:
   Any high-risk function containing an external call (`transferFrom`, ERC-4626 `deposit`/`redeem`, hook callback `onBefore*`/`onAfter*`, ETH `.call`, flashloan/unlock callback) MUST be split into:
   - `enter_*`: validates pre-call guards, updates pre-call storage, pushes a `CallFrame` onto `g.callStack` (modeling the live reentrancy window!)
   - Arbitrary interleaved `Action4` steps from ANY subsystem (including reentering the same or another contract while `callStack` is non-empty!)
   - `resume_*`: pops the `CallFrame`, reads post-call state (e.g., `postBalance - prevBalance`), and writes final state.
4. **1:1 Verbatim Line-by-Line Translation of High-Risk Functions**:
   Do NOT abstract security checks into booleans (e.g., `isAuthorized : Bool`). Translate the exact Solidity/Yul arithmetic (`cadd`/`csub`/`cmul` vs `uadd`/`usub`/`umul`, `mulDivDown`/`mulDivUp`, `toUintBits`), exact branch conditions, and exact `msg.sender` / `tx.origin` / transient-storage checks line-by-line with `file:line` annotations.
5. **Mandatory Entry-Point Completeness Gate (Anti-Omission Rule)**:
   Before writing `Shared.lean` or claiming a protocol is verified, enumerate **EVERY** `external`/`public` function (including inherited base-contract overloads!) across all in-scope contracts. Any handler touching funds, order creation/execution/cancellation, async ERC-7540 requests/cancels, oracle updates, liquidations, privileged parameter changes, arbitrary external calls/multicall, reward transfers, governance votes, or cross-chain message receipt MUST be modeled or explicitly marked `MODEL_GAP` / `OUT_OF_SCOPE`. Cover all 14 Universal Laws (`PO-1`..`PO-21`) and pass the Strict Triager Pre-Report Gate.

> Core EVM-256 / Yul + Assume-Guarantee library: `/home/pgi/trading/lean4-verify/Lean4Verify/EvmYulCore.lean`
> Proof obligation catalog: `references/proof-obligations.md`

---

## 5-Stage Execution Workflow (v3.1)

### Stage 0 — Live Scope, Full Call-Chain Deployment & Recent-PR Pre-Filter (Mandatory)
1. Verify official Immunefi/Cantina scope URLs and confirm target contracts are in scope.
2. Verify via `deployments/`, Sourcify, or RPC (`cast call`) that the full call chain is live and enabled on mainnet.
3. Check GitHub open/recent PRs, Issues, and known issues before writing any report.

### Stage 1 — Define `lean-auditor` & Build Adversarial Shared Ledger `<Proto>_v31_Shared.lean`
1. Ensure `lean-auditor` (`EnableWriteTools: true`) is defined.
2. Create `/home/pgi/trading/lean4-verify/Lean4Verify/<Proto>_v31_Shared.lean` with:
   - `inductive Actor` (`victim`, `attacker`, `vault`, `pool`, `router`, `externalVault`, etc.)
   - Real token & share ledgers (`bal : Actor → Token → Nat`, `ethBal : Actor → Nat`, `shares : Actor → Nat`, `allow : Actor → Actor → Token → Nat`)
   - `CallFrame` + `callStack : List CallFrame` for intra-step reentrancy!
   - Non-tautological conservation invariant (real backing + attacker cannot increase net value beyond legitimate deposits/swaps).
3. Partition all live production contracts **flatly** into **4 to 6 disjoint subsystems** (`SubA`..`SubD`, or `SubA`..`SubF` for large/multi-engine protocols so no single subagent becomes a long-tail bottleneck), each in its own namespace `Lean4Verify.<Proto>.Sub{A..F}`. Keep `EnableSubagentTools: false` on `lean-auditor` to prevent nested 429 quota bursts and `.lake/build` lock contention.

### Stage 2 — Phase 1: 4–6 Flat Parallel `lean-auditor` Subagents (Verbatim Lean-First + Reentrancy Frames)
Each subagent MUST:
1. Read its assigned Solidity/Yul files line-by-line.
2. Translate the highest-risk money-moving / accounting / hook / callback / math functions **verbatim** into `/home/pgi/trading/lean4-verify/Lean4Verify/<Proto>_v32_Sub{A..F}.lean`, splitting external calls into `enter_*` / `resume_*` frames.
3. Avoid unfolding deep loop functions directly inside `step` proofs — extract polymorphic `eval*` helpers to keep Lean 4 kernel WHNF fast.
4. Run `~/.elan/bin/lake build Lean4Verify.<Proto>_v32_Sub{A..F}` (0 errors, 0 warnings, 0 `sorry`).
5. Report either:
   - **BLOCKED PROOF → COUNTEREXAMPLE**: Concrete `Reachable` / `execTrace` counterexample theorem + exact `file:line`, OR
   - **LOCAL INVARIANT PROVED**: Compiled proof + explicit `assume` obligations for Phase 2.

### Stage 3 — Phase 2: Wrapper-Free Global Composition (`<Proto>_v32_Global.lean`)
1. Import `SubA..SubD` (or `SubA..SubF`) and invoke `EvmYulCore.compose4_inductive_invariant` / `compose5_inductive_invariant` / `compose6_inductive_invariant` on the **RAW** subsystems (**zero artificial wrapper guards**).
2. Attempt to prove global conservation across arbitrary interleaving — including intra-step reentrancy (`callStack ≠ []`)!
3. If `compose*_inductive_invariant` blocks on ANY branch, inspect the exact Solidity seam immediately — it is either a real cross-subsystem bug or an undocumented caller precondition.
4. Run `~/.elan/bin/lake build` (0 errors, 0 warnings, 0 `sorry`).

### Stage 4 — Mainnet Fidelity Check & Clean Submission Packaging
1. Confirm mainnet deployment, active status, and non-duplication.
2. For Immunefi reports, use the exact 4-section template (`## Brief/Intro`, `## Vulnerability Details`, `## Impact Details`, `## References`), classification-impact title, and **zero mentions of Lean 4**.
3. Defensive output only — never generate weaponized exploit scripts.
