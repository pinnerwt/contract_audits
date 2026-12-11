---
name: zk-circuit-audit
description: Repeatable ZK Circuit Soundness & Under-Constrained Audit Workflow for Noir (.nr), Halo2 (Rust), and Circom (.circom) protocols. Use whenever auditing ZK rollups, privacy pools, zkVMs, or ZK bridges for under-constrained witness bugs (e.g., Zcash Orchard 2026 assign_advice vs copy_advice, Noir unsafe/unconstrained leaks, Circom <-- without ===).
---

# ZK Circuit Soundness & Under-Constrained Audit Skill

## Core Threat Model: Why ZK Bugs Beat Traditional Audits
In ZK circuits, **Witness Generation** (computing values) is separate from **Constraint Enforcement** (proving values satisfy math). A single omitted constraint lets a malicious Prover supply an arbitrary false witness and still produce a valid proof (infinite minting, double-spending, forged state roots, bypassed nullifier checks).

## 4-Stage Audit Workflow

### Stage 0 — Check Known Issues & Scope
Always check `audits/`, `security/`, and recent PRs/advisories first to avoid duplicating known findings.

### Stage 1 — Automated Under-Constrained Surface Scan
Run the bundled scanner:
```bash
python3 /home/pgi/trading/.agents/skills/zk-circuit-audit/scripts/scan_zk_circuits.py <noir|halo2|circom> <target_dir>
```
- **Noir (`.nr`)**: Flags `unsafe { ... }` blocks calling `unconstrained fn` whose return values have no `assert` / `assert_eq` within 18 lines.
- **Halo2 (`.rs`)**: Flags `.assign_advice(...)` without nearby `constrain_equal` / `copy_advice` / `constrain_constant` (the exact Zcash Orchard May 2026 infinite-minting class).
- **Circom (`.circom`)**: Flags `<--` without nearby `===` or `<==`.

### Stage 2 — High-Value Soundness Checklist
For every flagged site and every core gadget (nullifiers, note commitments, Merkle membership, ECC scalar mul, range checks, array sorting/dedup, fee/balance conservation):
1. **Unconstrained Hints (`unsafe` / `assign_advice` / `<--`)**: Can a malicious prover replace the hint with *any* field element (0, `p - 1`, duplicate index, out-of-range integer) and still satisfy all downstream constraints?
2. **Array / Length / Sorting / Deduplication**: When proving "no duplicate nullifiers" or "sorted array", does the circuit constrain BOTH the permutation (every input appears in sorted output) AND strict inequality (`a[i] < a[i+1]`) AND zero-padding boundary?
3. **Field Arithmetic & Overflow / Aliasing**: Does `Field` -> `u32`/`u64`/`u128` or bit decomposition enforce `< p` (canonical field representation) and prevent wrap-around?
4. **ECC Edge Cases**: Point-at-infinity (`is_infinite`), zero scalar, point-on-curve check, cofactor clearing.
5. **Domain Separation & Siloing**: Are nullifiers, note hashes, and commitments properly siloed with `contract_address` / `domain_separator` so cross-contract or cross-tx collisions are impossible?

### Stage 3 — Concrete Soundness PoC
A valid ZK soundness finding MUST demonstrate:
- Exact file + line of the missing constraint,
- A concrete forged witness `(w_honest -> w_forged)` that violates the protocol invariant,
- Verification that **every** active constraint in the circuit still evaluates to `true` on `w_forged` (ideally via a passing `nargo test` / `cargo test` / `circom` witness test).
