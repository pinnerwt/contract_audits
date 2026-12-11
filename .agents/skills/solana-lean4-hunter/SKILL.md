---
name: solana-lean4-hunter
description: Machine-code-first Lean 4 formal verification and bug-hunting workflow for the Solana ecosystem (Anchor, Native Rust, Pinocchio, SPL Token/Token-2022, sBPF VM, Agave/Firedancer). Enforces that ALL Solana analyses and subagents build directly on top of the `/home/pgi/trading/audits/byte_verified/sol/lean` Lean 4 foundation (`Solana.FeatureGates`, `Solana.Sbpf.*`, `Solana.Runtime.*`), using content-addressed `VerifiedCodeSpec` theorem reuse, adversarial `AccountsDB` + CPI frame splitting, and wrapper-free Assume-Guarantee Global Composition. Use whenever auditing, modeling, or hunting Critical/High bugs in any Solana DeFi protocol, SPL program, or Solana core runtime/VM.
---

# Solana Ground-Up Lean 4 Bug Hunter (`solana-lean4-hunter`)

## Mandatory Ground-Up Foundation (Non-Negotiable)

**ALL Solana formal analyses, protocol models, and subagent proofs MUST be built inside `/home/pgi/trading/audits/byte_verified/sol/lean/`** and directly import our machine-checked foundation:

- **Feature Gates & sBPF Versions**: `Solana.FeatureGates` (`SbpfVersion.v0..v3`, `FeatureSet`)
- **sBPF Machine-Code ISA & VM**: `Solana.Sbpf.Types`, `Solana.Sbpf.Opcode`, `Solana.Sbpf.Memory`, `Solana.Sbpf.Semantics`, `Solana.Sbpf.Proofs`
- **Solana Runtime & Composition**: `Solana.Runtime.Accounts`, `Solana.Runtime.Cpi`, `Solana.Runtime.Composition`

> **Root Project**: `/home/pgi/trading/audits/byte_verified/sol/lean/` (`~/.elan/bin/lake build`, Lean 4.36.0, pure core, 0 Mathlib)
> **Protocol Proof Directory**: `/home/pgi/trading/audits/byte_verified/sol/lean/Solana/Protocols/<Proto>/`
> **Proof Obligation Catalog**: `references/solana-proof-obligations.md`

---

## Core Philosophy: Machine-Code-Grounded High-Sufficiency Verification

1. **Zero Compiler-Version Blind Faith (Machine-Code & Feature-Gate Grounding)**:
   - Never assume Rust source arithmetic is checked without verifying `Cargo.toml` (`overflow-checks = true` in the workspace root `[profile.release]`) and checking for silent `as u64` / `as i64` casts.
   - Every model MUST explicitly pin its target `FeatureSet` (`FeatureSet.v0`..`v3` or custom mainnet epoch gates).
   - Shared on-chain CPI targets (e.g., SPL Token, Token-2022, System Program) MUST be modeled as `VerifiedCodeSpec` pinned to `(codeDigest, FeatureSet)` and reused via `Solana.Sbpf.Proofs.verified_spec_reusable`. Never casually assume a CPI target's behavior if its bytecode hash or `FeatureSet` differs.
   - For high-risk hot paths (math kernels, `unsafe` / `bytemuck` zero-copy layouts, overflow guards), refine or counterexample-check the actual sBPF instruction sequence directly in `Solana.Sbpf.Semantics`.

2. **No Artificial Wrappers in `Global.lean` (Anti-Masking Rule)**:
   - `Solana.Runtime.Composition.compose2` / `compose4` / `compose6_inductive_invariant` MUST compose the **raw** protocol subsystems directly.
   - NEVER wrap a subsystem in an invented `if checkInv s' then .ok s' else .error ...` guard to make composition pass. If composition blocks on a branch, inspect the exact Rust/sBPF seam — either the program genuinely enforces that check (prove it inside the subsystem) or you just uncovered a cross-instruction / cross-protocol 0-day.

3. **Adversarial Multi-Account `AccountsDB` (Anti-Tautology Rule)**:
   - NEVER use a tautological `attackerStolen : Nat` field that no transition increments.
   - Model real `Solana.Runtime.AccountsDB` accounts (`Pubkey → Account`), real `AccountMeta` lists supplied by an arbitrary attacker (who can pass **any** `Pubkey`, spoof `owner`, omit `isSigner`, pass **duplicate mutable accounts**, pass uninitialized/closed accounts, or inject arbitrary `remaining_accounts` and CPI program IDs).
   - Target invariants MUST instantiate the **14 Universal First-Principles Laws** in `Solana.Ecosystem.FirstPrinciples` (including `Solana.Ecosystem.ExtendedLaws` and `Solana.Ecosystem.FrontierLaws`) rather than ad-hoc post-hoc checklists:
     1. **`NoRiskFreeExtraction`** (Law I): under fixed external prices, no finite permissionless action sequence increases `netValue attacker`.
     2. **`GlobalVaultSolvency`** (Law II): `actualVaultBal s v ≥ vaultLiabilities s v` in every reachable state.
     3. **`VaultLiveness`** (Law III): every user with `maturedClaim > 0` in an unpaused state has a succeeding permissionless exit delivering `≥ maturedClaim`.
     4. **`NoFreeOption`** (Law IV): in any two-step async execution protocol (keeper market orders, async LP deposits/withdrawals, RFQ/intents, delayed oracle vaults), no pending price-taking commitment combines strict MtM upside on `p_good` with a permissionless zero-downside cancel on `p_bad`.
     5. **`CurveMonotonicity` & `NoSplitAmplification`** (Law V): micro-step invariant non-erosion (`D(s') ≥ D(s)`, `K(s') ≥ K(s)`) and split subadditivity (`out(a) + out(b) ≤ out(a + b)`).
     6. **`NoIntraBlockPriceDistortion`** (Law VI): single-block permissionless actions cannot distort protocol-derived internal pricing metrics beyond `maxBpsDrift`, and mid-CPI/reentrancy `view` prices match `safeRefPrice`.
     7. **`TimelockEnforced` & `BoundedSingleStepBlastRadius`** (Law VII): EVERY critical privileged parameter/upgrade entry point enforces `minTimelockDelay`, and single-step outflows obey an on-chain circuit breaker.
     8. **`CrossDomainConservation` & `CanonicalAuthBinding`** (Law VIII): destination mints never exceed source locks/burns, and cryptographic auth binds all economic fields canonically with single-use consumption.
     9. **`LiquidationLiveness`, `NoSelfLiquidationProfit`, `BadDebtIsolation`** (Law IX): unhealthy positions remain permissionlessly liquidatable with non-negative incentive, self-liquidation is non-profitable, and isolated collateral shocks cannot break unrelated markets.
     10. **`AuthorityConfinement`** (Law X): every CPI touching PDA-signed vaults validates canonical program IDs (`Cashio $52M`) and mutable account pairs enforce `src ≠ dst` (or preserve exact conservation on aliasing).
     11. **`OracleIntegrity`** (Law XI): multi-slot staleness, confidence/circuit-breaker bounds, no hardcoded `1:1` peg for depeggable assets, and no borrowing against unrealized thin-market PnL (`Mango $114M`).
     12. **`BoundaryAndBitSafety`** (Law XII): CLMM tick-crossing involution (`KyberSwap Elastic $48.8M`), zero silent bit-shift/narrowing wrap (`Cetus $223M`), and empty-pool (`supply == 0`) first-depositor donation resilience (`Sonne $20M`).
     13. **`RewardAndGovSnapshot`** (Law XIII): share transfers checkpoint rewards, discrete yield distributions resist single-slot sandwiching (`Penpie $27M`), and governance votes use strictly past-slot snapshots (`Beanstalk $182M`).
     14. **`VmStorageAndTokenSafety`** (Law XIV): closed accounts zero discriminators, a single frozen/blacklisted user never bricks batch/queue liveness, and Token-2022 `PermanentDelegate`/`TransferFee`/`TransferHook` extensions are safely gated.

4. **Intra-Step CPI Reentrancy & Stale Reload Frame Splitting**:
   - Any instruction performing a CPI (`sol_invoke`, `sol_invoke_signed`, Anchor `CpiContext`, Token-2022 transfer hook) MUST be split into:
     - `enter_*`: runs pre-CPI validation & state updates, caches deserialized account structs (modeling Anchor's in-memory `Account<T>`!), and pushes a `CpiFrame` onto `callStack`.
     - Arbitrary interleaved actions (including CPI target mutating shared accounts or reentering!).
     - `resume_*`: pops the `CpiFrame`. If the Rust code does **not** call `account.reload()?`, `resume_*` MUST read the **stale cached struct** from the `CpiFrame` rather than the live `AccountsDB`!

5. **1:1 Verbatim Line-by-Line Translation**:
   - Do NOT abstract security checks into booleans (e.g., `isValidAccount : Bool`).
   - Translate exact Rust / Anchor constraints (`owner`, `isSigner`, `isWritable`, 8-byte discriminator, PDA `seeds`/`bump`, `has_one`, `constraint`, `init_if_needed`, `close`, `checked_*` vs wrapping ops, `u64`/`u128`/`i128` casts, Token-2022 transfer fees) line-by-line with `file:line` annotations.

6. **Mandatory Entry-Point Completeness Gate (Anti-Omission Rule)**:
   - Before writing `Shared.lean` or claiming any protocol is verified, enumerate **EVERY** public `#[instruction]` / processor entrypoint across all in-scope programs.
   - Any instruction touching **funds, order creation/execution/cancellation, async deposits/withdrawals, oracle updates, liquidations, privileged parameter changes, or cross-chain message receipt** MUST be translated into the model OR explicitly documented as `MODEL_GAP` / `OUT_OF_SCOPE` in the header. Never mark a protocol "verified" if an entire async/order/cancel/admin handler is omitted!

---

## 5-Stage Execution Workflow

### Stage 0 — Live Scope, On-Chain Bytecode & Recent-PR Pre-Filter (Mandatory)
1. Verify official Immunefi / Cantina / Sherlock scope URLs and confirm target Program IDs are in scope.
2. Check mainnet deployment (`ProgramData` address, upgrade authority, verifiable build status, `Cargo.toml` `[profile.release]` `overflow-checks`, `rust-toolchain.toml`, and sBPF version).
3. Check GitHub open/recent PRs, Issues, and known-issues lists to avoid duplicates.

### Stage 1 — Define `solana-lean-auditor` & Build Shared Protocol State
1. Define a write-enabled subagent `solana-lean-auditor` (`EnableWriteTools: true`, **`EnableSubagentTools: false`** to prevent nested 429 bursts and `.lake/build` lock contention).
   - Its system prompt MUST mandate: all files go in `/home/pgi/trading/audits/byte_verified/sol/lean/Solana/Protocols/<Proto>/`, import `Solana.FeatureGates`, `Solana.Sbpf.*`, and `Solana.Runtime.*`, and compile with `~/.elan/bin/lake build` (0 errors, 0 warnings, 0 `sorry`, 0 custom axioms).
2. Create `/home/pgi/trading/audits/byte_verified/sol/lean/Solana/Protocols/<Proto>/Shared.lean`:
   - Real `AccountsDB` + protocol account state + CPI `callStack` (with cached pre-CPI structs for reload checking).
   - Shared CPI specs (e.g., importing `Solana.Protocols.SplToken` once built).
   - Real non-tautological economic conservation invariant.
3. Partition the protocol's instructions/programs **flatly** into **2 to 6 disjoint subsystems** (`SubA`..`SubF`).

### Stage 2 — Phase 1: Flat Parallel `solana-lean-auditor` Subagents
Each subagent MUST:
1. Read its assigned Rust / Anchor / Pinocchio / sBPF files line-by-line.
2. Translate the highest-risk instructions verbatim into `/home/pgi/trading/audits/byte_verified/sol/lean/Solana/Protocols/<Proto>/Sub{A..F}.lean`, checking every proof obligation in `references/solana-proof-obligations.md` (`SPO-1`..`SPO-19`) and applying the Strict Triager Pre-Report Gate.
3. Keep proofs fast (**Mandatory Resource Hygiene**):
   - **Hard File Size Cap**: Keep each `.lean` file **≤ 600 lines**. Split large protocols into `Shared.lean` + `SubA`/`SubB` + `Global.lean` + `CpiSpec.lean` so incremental `lake build` finishes in 1–3 seconds.
   - **No Repeated `by decide` on Heavy `2^64`/`2^128` Step Functions**: Evaluate concrete counterexamples via a single compact `Bool` check or direct small-scale arithmetic — NEVER call `by decide` multiple times on full Q64.64/u128 `step*` functions.
   - **15s Build Circuit-Breaker**: If `lake build <Module>` takes > 15s, immediately stop and split the module or replace `repeat (any_goals ...)` / heavy `decide` with targeted `cases`/`rw` + `ite_err_eq_ok`.
   - Extract polymorphic `eval*` helpers rather than unfolding deep loops inside `step` proofs.
4. Build inside `/home/pgi/trading/audits/byte_verified/sol/lean`:
   ```bash
   cd /home/pgi/trading/audits/byte_verified/sol/lean && ~/.elan/bin/lake build Solana.Protocols.<Proto>.SubA
   ```
   Confirm **0 errors, 0 warnings, 0 `sorry`, 0 custom axioms**.
5. Report either:
   - **BLOCKED PROOF → COUNTEREXAMPLE**: Concrete `Reachable` / `exec` counterexample theorem + exact `file:line`, OR
   - **LOCAL INVARIANT PROVED**: Compiled proof + explicit `assume` obligations for Phase 2.

### Stage 3 — Phase 2: Wrapper-Free Global Composition (`Global.lean`) & Caller CPI Specs (`CpiSpec.lean`)
1. Create `/home/pgi/trading/audits/byte_verified/sol/lean/Solana/Protocols/<Proto>/Global.lean` importing `SubA..SubF`.
2. Invoke `Solana.Runtime.compose2_inductive_invariant` / `compose4_inductive_invariant` / `compose6_inductive_invariant` on the **RAW** subsystems (**zero artificial wrapper guards**).
3. Attempt to prove global conservation across arbitrary instruction interleaving, CPI reentrancy, and multi-protocol interactions.
4. If composition blocks on ANY seam, inspect the exact Rust/sBPF interaction immediately — it is either a real cross-instruction/cross-protocol vulnerability or an undocumented caller precondition.
5. **Mandatory Reusable `CpiSpec.lean` & Token Risk Classification**:
   - Create `/home/pgi/trading/audits/byte_verified/sol/lean/Solana/Protocols/<Proto>/CpiSpec.lean` exporting caller-facing CPI Hoare-triple theorems (Postcondition + Frame Condition on unrelated accounts/pools + Reentrancy/Hook boundary + pinned `FeatureSet`) so future protocols invoking `<Proto>` via CPI can reuse these proofs directly.
   - Classify which `Solana.Protocols.TokenRisk.RiskTier` (`tier0Safe`..`tier4PermanentDelegate`) mints/pools are safe vs. **AT RISK** under `<Proto>`.
6. Run `cd /home/pgi/trading/audits/byte_verified/sol/lean && ~/.elan/bin/lake build` (0 errors, 0 warnings, 0 `sorry`).

### Stage 4 — Live Mainnet Status, Exact Value-at-Risk & Consolidated Reporting
1. **Mandatory Live Mainnet Status & Exact Value-at-Risk (VaR)**:
   - Before grading ANY High/Critical finding, ALWAYS query live Solana Mainnet RPC (`https://api.mainnet-beta.solana.com`) and/or DeFiLlama API to inspect the **actual deployed mainnet program, live vaults/markets/escrows, and current balances**.
   - Compute a **concrete USD Value at Risk** (not a vague guess!) + **Impact Class** (`Direct Theft` / `Permanent Freeze` / `Temporary DoS` / `Accounting Corruption`) + **Attacker Privilege** (`100% Permissionless` / `Requires Admin/Keeper` / `Requires Token Issuer Key`). Flag `<$1k` dust immediately as Skip.
   - Verify non-duplication against `SECURITY.md` / known issues / recent PRs.
2. **Unified Report Repository**:
   - Save ALL clean submission reports in `/home/pgi/trading/report/solana/<proto>_<bug>_report.md` and update `/home/pgi/trading/report/solana/INDEX.md`.
3. For Immunefi submissions, use the standard 4-section template (`## Brief/Intro`, `## Vulnerability Details`, `## Impact Details`, `## References`) with **zero mentions of Lean 4**.
4. Defensive research output only — never generate weaponized mainnet exploit scripts.
