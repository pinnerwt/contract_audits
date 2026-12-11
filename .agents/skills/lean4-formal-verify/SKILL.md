---
name: lean4-formal-verify
description: Machine-checked Lean 4 formal verification workflow for ZK circuit soundness (under-constrained witness proofs & counterexamples) and DeFi non-linear fixed-point math invariants (where SMT/Z3/Halmos time out). Use whenever the user asks to formally prove a smart contract invariant, verify a ZK circuit gadget in Lean 4, or escalate a non-linear math property beyond Halmos.
---

# Lean 4 Formal Verification Skill (ZK Soundness & DeFi Non-Linear Math)

## Why Lean 4?
- **Zero-Hallucination Referee**: Every theorem must compile under `lake build` with **zero `sorry`**. If a circuit or protocol has an under-constrained bug, the soundness proof gets stuck at the exact missing hypothesis — which immediately yields a concrete counterexample theorem (`∃ w, Constraints w ∧ ¬ Spec w`).
- **Solves Non-Linear Math Where SMT (Z3/Yices/Halmos) Times Out**: 128-bit / 256-bit `mulDivDown` products, slashing ratios, AMM curves, and arbitrary-precision finite field constraints prove cleanly via algebraic `calc` chains and `Nat` lemmas.

## Workspace
- Root: `/home/pgi/trading/lean4-verify`
- Toolchain: `~/.elan/bin/lean`, `~/.elan/bin/lake`
- Build command:
  ```bash
  export PATH="$HOME/.elan/bin:$PATH"
  cd /home/pgi/trading/lean4-verify && lake build
  ```

## Repeatable 4-Step Workflow
1. **Model the Witness / State (`structure`)**: Translate the Solidity function or ZK circuit (Noir/Halo2/Circom) into a pure Lean 4 `structure` and `def` predicates (`CircuitConstraints`, `HonestSpec`, or `mulDivDown` state transitions).
2. **Attempt Universal Soundness (`∀ w, Constraints w → Spec w`)**:
   - Prove with `calc`, `Nat.mul_div_le`, `Nat.le_of_mul_le_mul_right`, `omega`, `simp`, `rcases`.
   - **Never leave `sorry`**.
3. **Extract Counterexamples When Soundness Fails**:
   - If a subgoal cannot be closed (e.g., `internal_base` is unconstrained), flip the goal to `∃ w, Constraints w ∧ ¬ Spec w` and exhibit the concrete forged witness!
   - Translate that concrete witness directly back into a Foundry / `nargo test` / `cargo test` PoC for Cantina / Immunefi disclosure.
4. **Verify Zero `sorry` & Clean Build**:
   ```bash
   ! grep -rn "\bsorry\b" Lean4Verify/ && lake build
   ```
