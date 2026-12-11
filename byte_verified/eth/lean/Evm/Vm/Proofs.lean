/-
  Evm/Vm/Proofs.lean — Machine-Checked EVM Soundness, Hardfork & PCC Theorems

  Proves the foundational theorems of the EVM layer (0 `sorry`, 0 custom axioms):
    1. VM Determinism (`step_deterministic`, `exec_deterministic`)
    2. Gas Strict Monotonicity (`step_gas_decreases`) -> Guaranteed Bounded Termination
    3. `STATICCALL` Write-Protection Soundness (`step_static_preserves_storage`, `exec_static_preserves_storage`):
       Under Byzantium+ (`enableStaticCall = true`), NO bytecode sequence executed in
       `staticMode = true` can ever mutate persistent `storage`, EIP-1153 `transient`
       storage, or `markedForDeletion`!
    4. Hardfork Divergence Proofs:
       - `push0_rejected_london_allowed_shanghai` (EIP-3855)
       - `tload_tstore_rejected_shanghai_allowed_cancun` (EIP-1153)
       - `selfdestruct_eip6780_preserves_existing_contract_cancun` (EIP-6780)
       - `eip7702_delegated_eoa_flag_divergence` (EIP-7702 Cancun vs Prague)
    5. Proof-Carrying Code (PCC) Theorem Reuse:
       - `VerifiedCodeSpec`: Hoare specification pinned to `(codeDigest, HardforkConfig)`
       - `verified_spec_reusable`: any contract with identical bytecode automatically
         inherits the proven specification without re-proving!
    6. EVM 256-Bit Bytecode Refinement (Wrapping vs Checked `ADD`):
       - `evm_wrapping_add_silent_overflow_counterexample`: raw `ADD` (`unchecked` / `<0.8`) wraps `2^256 - 1 + 1 = 0`!
       - `add256_wrap_iff_overflow`: exact 256-bit BitVec equivalence!
       - `evm_checked_add_refines_nat_add`: Solidity `>=0.8` checked `ADD + LT + JUMPI + REVERT`
         refines exact mathematical addition on all non-overflowing 256-bit inputs!
-/

import Evm.Hardforks
import Evm.Vm.Types
import Evm.Vm.Opcode
import Evm.Vm.Memory
import Evm.Vm.Semantics

namespace Evm.Vm.Proofs

/-! ### 1. VM Determinism -/

theorem step_deterministic (cfg : HardforkConfig) (prog : Program) (st : VmState)
    {r1 r2 : EvmResult VmState}
    (h1 : step cfg prog st = r1) (h2 : step cfg prog st = r2) :
    r1 = r2 :=
  h1.symm.trans h2

theorem exec_deterministic (cfg : HardforkConfig) (prog : Program) (fuel : Nat) (st : VmState)
    {r1 r2 : EvmResult VmState}
    (h1 : exec cfg prog fuel st = r1) (h2 : exec cfg prog fuel st = r2) :
    r1 = r2 :=
  h1.symm.trans h2

/-! ### 2. Strict Gas Monotonicity (Guaranteed Bounded Termination) -/

theorem step_gas_decreases {cfg : HardforkConfig} {prog : Program} {st st' : VmState}
    (hnh : st.halted = false)
    (h   : step cfg prog st = .ok st') :
    st'.gasLeft < st.gasLeft := by
  unfold step at h
  simp only [hnh, Bool.false_eq_true, ↓reduceIte] at h
  cases hpc : prog.code[st.pc]? with
  | none =>
      simp only [hpc] at h
      split at h
      · cases h
      · cases h; dsimp; omega
  | some op =>
      simp only [hpc] at h
      have hpos : baseGasCost op ≥ 1 := baseGasCost_pos op
      split at h
      · cases h
      · rename_i hge
        cases hval : validateOpcode cfg st.env.staticMode op with
        | error e => simp [hval] at h
        | ok u =>
            simp only [hval] at h
            cases op with
            | stop => cases h; dsimp; omega
            | add | mul | sub | div | mod | lt | gt | eq | bitAnd | bitOr | bitXor | shl | shr =>
                cases hstk : st.stack with
                | nil => simp [hstk] at h
                | cons a rest =>
                    cases rest with
                    | nil => simp [hstk] at h
                    | cons b rest2 => simp [hstk] at h; subst h; dsimp; omega
            | iszero | bitNot | pop | mload | sload | tload | selfdestruct =>
                cases hstk : st.stack with
                | nil => simp [hstk] at h
                | cons a rest => simp [hstk] at h; subst h; dsimp; omega
            | address | caller | callvalue | gas | push0 | push _ =>
                dsimp only at h
                split at h
                · cases h
                · cases h; dsimp; omega
            | dup n =>
                cases hd : dupStack cfg st.stack n <;> simp [hd] at h
                subst h; dsimp; omega
            | swap n =>
                cases hs : swapStack st.stack n <;> simp [hs] at h
                subst h; dsimp; omega
            | mstore | sstore | tstore | ret =>
                cases hstk : st.stack with
                | nil => simp [hstk] at h
                | cons a rest =>
                    cases rest with
                    | nil => simp [hstk] at h
                    | cons b rest2 => simp [hstk] at h; subst h; dsimp; omega
            | jump =>
                cases hstk : st.stack with
                | nil => simp [hstk] at h
                | cons d rest =>
                    simp [hstk] at h
                    split at h
                    · cases h; dsimp; omega
                    · cases h
            | jumpi =>
                cases hstk : st.stack with
                | nil => simp [hstk] at h
                | cons d rest =>
                    cases rest with
                    | nil => simp [hstk] at h
                    | cons c rest2 =>
                        simp [hstk] at h
                        split at h
                        · cases h; dsimp; omega
                        · split at h
                          · cases h; dsimp; omega
                          · cases h
            | jumpdest => cases h; dsimp; omega
            | revert =>
                cases hstk : st.stack with
                | nil => simp [hstk] at h
                | cons a rest =>
                    cases rest with
                    | nil => simp [hstk] at h
                    | cons b rest2 => simp [hstk] at h
            | invalid => simp at h

/-! ### 3. `STATICCALL` (EIP-214) Storage & Transient-Storage Immutability -/

theorem step_static_preserves_storage {cfg : HardforkConfig} {prog : Program} {st st' : VmState}
    (hSc : cfg.enableStaticCall = true)
    (hSt : st.env.staticMode = true)
    (h   : step cfg prog st = .ok st') :
    st'.state.storage = st.state.storage ∧
    st'.state.transient = st.state.transient ∧
    st'.state.markedForDeletion = st.state.markedForDeletion ∧
    st'.env.staticMode = true := by
  unfold step at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, hSt⟩
  · cases hpc : prog.code[st.pc]? with
    | none =>
        simp only [hpc] at h
        split at h
        · cases h
        · cases h; exact ⟨rfl, rfl, rfl, hSt⟩
    | some op =>
        simp only [hpc] at h
        split at h
        · cases h
        · cases hval : validateOpcode cfg st.env.staticMode op with
          | error e => simp [hval] at h
          | ok u =>
              simp only [hval] at h
              cases op with
              | sstore =>
                  simp [validateOpcode, hSt, hSc] at hval
              | tstore =>
                  by_cases ht : cfg.enableTransientStore <;> simp [validateOpcode, hSt, hSc, ht] at hval
              | selfdestruct =>
                  simp [validateOpcode, hSt, hSc] at hval
              | stop | jumpdest => cases h; exact ⟨rfl, rfl, rfl, hSt⟩
              | add | mul | sub | div | mod | lt | gt | eq | bitAnd | bitOr | bitXor | shl | shr =>
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons a rest =>
                      cases rest with
                      | nil => simp [hstk] at h
                      | cons b rest2 => simp [hstk] at h; subst h; exact ⟨rfl, rfl, rfl, hSt⟩
              | iszero | bitNot | pop | mload | sload | tload =>
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons a rest => simp [hstk] at h; subst h; exact ⟨rfl, rfl, rfl, hSt⟩
              | address | caller | callvalue | gas | push0 | push _ =>
                  dsimp only at h
                  split at h
                  · cases h
                  · cases h; exact ⟨rfl, rfl, rfl, hSt⟩
              | dup n =>
                  cases hd : dupStack cfg st.stack n <;> simp [hd] at h
                  subst h; exact ⟨rfl, rfl, rfl, hSt⟩
              | swap n =>
                  cases hs : swapStack st.stack n <;> simp [hs] at h
                  subst h; exact ⟨rfl, rfl, rfl, hSt⟩
              | mstore | ret =>
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons a rest =>
                      cases rest with
                      | nil => simp [hstk] at h
                      | cons b rest2 => simp [hstk] at h; subst h; exact ⟨rfl, rfl, rfl, hSt⟩
              | jump =>
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons d rest =>
                      simp [hstk] at h
                      split at h
                      · cases h; exact ⟨rfl, rfl, rfl, hSt⟩
                      · cases h
              | jumpi =>
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons d rest =>
                      cases rest with
                      | nil => simp [hstk] at h
                      | cons c rest2 =>
                          simp [hstk] at h
                          split at h
                          · cases h; exact ⟨rfl, rfl, rfl, hSt⟩
                          · split at h
                            · cases h; exact ⟨rfl, rfl, rfl, hSt⟩
                            · cases h
              | revert =>
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons a rest =>
                      cases rest with
                      | nil => simp [hstk] at h
                      | cons b rest2 => simp [hstk] at h
              | invalid => simp at h

theorem exec_static_preserves_storage {cfg : HardforkConfig} {prog : Program}
    (hSc : cfg.enableStaticCall = true) :
    ∀ fuel st st', st.env.staticMode = true → exec cfg prog fuel st = .ok st' →
      st'.state.storage = st.state.storage ∧
      st'.state.transient = st.state.transient ∧
      st'.state.markedForDeletion = st.state.markedForDeletion := by
  intro fuel
  induction fuel with
  | zero =>
      intro st st' _ h
      unfold exec at h
      split at h
      · cases h; exact ⟨rfl, rfl, rfl⟩
      · cases h
  | succ n ih =>
      intro st st' hSt h
      unfold exec at h
      split at h
      · cases h; exact ⟨rfl, rfl, rfl⟩
      · cases hstep : step cfg prog st with
        | error e => simp [hstep] at h
        | ok st1  =>
            simp [hstep] at h
            obtain ⟨hs1, ht1, hd1, hSt1⟩ := step_static_preserves_storage hSc hSt hstep
            obtain ⟨hs2, ht2, hd2⟩ := ih st1 st' hSt1 h
            exact ⟨hs2.trans hs1, ht2.trans ht1, hd2.trans hd1⟩

/-! ### 4. Hardfork Divergence Theorems -/

/-- EIP-3855: `PUSH0` is rejected in London but allowed in Shanghai+. -/
theorem push0_rejected_london_allowed_shanghai :
    (∃ msg, validateOpcode HardforkConfig.london false .push0 = .error (.UnsupportedOpcode msg)) ∧
    validateOpcode HardforkConfig.shanghai false .push0 = .ok () :=
  ⟨⟨_, rfl⟩, rfl⟩

/-- EIP-1153: `TLOAD`/`TSTORE` are rejected in Shanghai but allowed in Cancun+. -/
theorem tload_tstore_rejected_shanghai_allowed_cancun :
    (∃ msg, validateOpcode HardforkConfig.shanghai false .tload = .error (.UnsupportedOpcode msg)) ∧
    (∃ msg, validateOpcode HardforkConfig.shanghai false .tstore = .error (.UnsupportedOpcode msg)) ∧
    validateOpcode HardforkConfig.cancun false .tload = .ok () ∧
    validateOpcode HardforkConfig.cancun false .tstore = .ok () ∧
    validateOpcode HardforkConfig.cancun true .tstore = .error .WriteProtection :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl⟩

/-- EIP-6780: In Cancun+, `SELFDESTRUCT` does NOT delete a pre-existing contract (`createdInTx = false`),
    whereas in Shanghai it unconditionally marks the contract for deletion! -/
theorem selfdestruct_eip6780_divergence :
    let prog : Program := { codeDigest := w256 0x6780, code := #[.selfdestruct] }
    let st0  : VmState := { stack := [w256 1], state := { createdInTx := false }, gasLeft := 10000 }
    (∃ stS, step HardforkConfig.shanghai prog st0 = .ok stS ∧ stS.state.markedForDeletion = true) ∧
    (∃ stC, step HardforkConfig.cancun prog st0 = .ok stC ∧ stC.state.markedForDeletion = false) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- EIP-7702: EOA code delegation is disabled in Cancun and enabled in Prague (Pectra). -/
theorem eip7702_delegated_eoa_divergence :
    HardforkConfig.cancun.enableEip7702 = false ∧
    HardforkConfig.prague.enableEip7702 = true :=
  ⟨rfl, rfl⟩

/-! ### 5. Proof-Carrying Code (PCC): Content-Addressed Bytecode Theorem Reuse -/

structure VerifiedCodeSpec (cfg : HardforkConfig) where
  prog  : Program
  pre   : VmState → Prop
  post  : VmState → VmState → Prop
  fuel  : Nat
  sound : ∀ st, pre st → ∃ st', exec cfg prog fuel st = .ok st' ∧ post st st'

theorem verified_spec_reusable {cfg : HardforkConfig}
    (spec : VerifiedCodeSpec cfg) (prog' : Program)
    (hSameCode : prog'.code = spec.prog.code) :
    ∀ st, spec.pre st → ∃ st', exec cfg prog' spec.fuel st = .ok st' ∧ spec.post st st' := by
  intro st hpre
  obtain ⟨st', hexec, hpost⟩ := spec.sound st hpre
  refine ⟨st', ?_, hpost⟩
  have hEq : ∀ f s, exec cfg prog' f s = exec cfg spec.prog f s := by
    intro f
    induction f with
    | zero => intro s; rfl
    | succ n ih =>
        intro s
        unfold exec
        split
        · rfl
        · have hstep : step cfg prog' s = step cfg spec.prog s := by
            unfold step Program.isValidJumpDest
            rw [hSameCode]
          rw [hstep]
          cases step cfg spec.prog s with
          | error e => rfl
          | ok s1   => exact ih s1
  rw [hEq]
  exact hexec

/-! ### 6. EVM 256-Bit Bytecode Refinement: `unchecked` Wrapping `ADD` vs Solidity `>=0.8` Checked `ADD` -/

/-- Raw EVM bytecode for `unchecked { return a + b; }` (input stack `[a, b]`):
    0: `ADD`, 1: `PUSH0`, 2: `MSTORE`, 3: `PUSH 32`, 4: `PUSH0`, 5: `RETURN` -/
def progWrappingAdd : Program := {
  codeDigest := w256 0xE001
  code := #[.add, .push0, .mstore, .push (w256 32), .push0, .ret]
}

/-- Raw EVM bytecode for Solidity `>=0.8` checked `return a + b;` (input stack `[a, b]`):
    0: `DUP1`       -- `[a, a, b]`
    1: `SWAP2`      -- `[b, a, a]`
    2: `ADD`        -- `[b + a, a]`
    3: `DUP1`       -- `[sum, sum, a]`
    4: `SWAP2`      -- `[a, sum, sum]`
    5: `GT`         -- `[a > sum ? 1 : 0, sum]`  (true iff overflow!)
    6: `PUSH 12`    -- `[12, ov, sum]`
    7: `JUMPI`      -- jump to pc=12 (REVERT) if overflow!
    8: `PUSH0`      -- `[0, sum]`
    9: `MSTORE`     -- mem[0] := sum
    10: `PUSH 32`
    11: `PUSH0`
    -- Wait: let's put `RETURN` at 12 and `JUMPDEST; REVERT` at 13..15! -/
def progCheckedAdd : Program := {
  codeDigest := w256 0xE002
  code := #[
    .dup 1,            -- 0:  [a, a, b]
    .swap 2,           -- 1:  [b, a, a]
    .add,              -- 2:  [sum, a]
    .dup 1,            -- 3:  [sum, sum, a]
    .swap 2,           -- 4:  [a, sum, sum]
    .gt,               -- 5:  [a > sum, sum]
    .push (w256 13),   -- 6:  [13, ov, sum]
    .jumpi,            -- 7:  if ov ≠ 0 -> pc=13 else pc=8
    .push0,            -- 8:  [0, sum]
    .mstore,           -- 9:  mem[0] := sum
    .push (w256 32),   -- 10: [32]
    .push0,            -- 11: [0, 32]
    .ret,              -- 12: return mem[0] = sum
    .jumpdest,         -- 13: overflow handler
    .push0,            -- 14: [0]
    .push0,            -- 15: [0, 0]
    .revert            -- 16: REVERT
  ]
}

/-- **Counterexample**: Unchecked EVM `ADD` silently wraps `MAX_UINT256 + 1 = 0`! -/
theorem evm_wrapping_add_silent_overflow_counterexample :
    let st0 : VmState := { stack := [w256 MAX_UINT256, w256 1], gasLeft := 100 }
    ∃ st', exec HardforkConfig.cancun progWrappingAdd 10 st0 = .ok st' ∧
           st'.halted = true ∧ st'.returnWord = w256 0 :=
  ⟨_, rfl, rfl, rfl⟩

/-- **Exact 256-Bit Bitvector Theorem**: `(b + a).toNat < a.toNat ↔ a.toNat + b.toNat ≥ 2^256`. -/
theorem add256_wrap_iff_overflow (a b : Word256) :
    (b + a).toNat < a.toNat ↔ a.toNat + b.toNat ≥ 2 ^ 256 := by
  have ha : a.toNat < 2 ^ 256 := a.isLt
  have hb : b.toNat < 2 ^ 256 := b.isLt
  have hsum : (b + a).toNat = (b.toNat + a.toNat) % 2 ^ 256 := BitVec.toNat_add b a
  rw [hsum]
  omega

/-- **End-to-End EVM Bytecode Refinement**: For ANY non-overflowing 256-bit `a, b`,
    `progCheckedAdd` halts with `returnWord.toNat = a.toNat + b.toNat` (exact mathematical sum)! -/
theorem evm_checked_add_refines_nat_add (a b : Word256) (hNoOv : a.toNat + b.toNat < 2 ^ 256)
    (gas : Nat) (hgas : gas ≥ 100) :
    let st0 : VmState := { stack := [a, b], gasLeft := gas }
    ∃ st', exec HardforkConfig.cancun progCheckedAdd 20 st0 = .ok st' ∧
           st'.halted = true ∧ st'.returnWord.toNat = a.toNat + b.toNat := by
  have hExact : (b + a).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add]
    have hcomm : b.toNat + a.toNat = a.toNat + b.toNat := Nat.add_comm _ _
    rw [hcomm]
    exact Nat.mod_eq_of_lt hNoOv
  have hNotGt : ¬ (a.toNat > (b + a).toNat) := by omega
  have hNotGtBool : decide (a.toNat > (b + a).toNat) = false := decide_eq_false hNotGt
  have hg0 : ¬ (gas < 3) := by omega
  have hg1 : ¬ (gas - 3 < 3) := by omega
  have hg2 : ¬ (gas - 3 - 3 < 3) := by omega
  have hg3 : ¬ (gas - 3 - 3 - 3 < 3) := by omega
  have hg4 : ¬ (gas - 3 - 3 - 3 - 3 < 3) := by omega
  have hg5 : ¬ (gas - 3 - 3 - 3 - 3 - 3 < 3) := by omega
  have hg6 : ¬ (gas - 3 - 3 - 3 - 3 - 3 - 3 < 3) := by omega
  have hg7 : ¬ (gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 < 10) := by omega
  have hg8 : ¬ (gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 < 2) := by omega
  have hg9 : ¬ (gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 < 3) := by omega
  have hg10 : ¬ (gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 - 3 < 3) := by omega
  have hg11 : ¬ (gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 - 3 - 3 < 2) := by omega
  have hg12 : ¬ (gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 - 3 - 3 - 2 < 1) := by omega
  let cfg := HardforkConfig.cancun
  let s0  : VmState := { pc := 0,  stack := [a, b], gasLeft := gas }
  let s1  : VmState := { pc := 1,  stack := [a, a, b], gasLeft := gas - 3 }
  let s2  : VmState := { pc := 2,  stack := [b, a, a], gasLeft := gas - 3 - 3 }
  let s3  : VmState := { pc := 3,  stack := [b + a, a], gasLeft := gas - 3 - 3 - 3 }
  let s4  : VmState := { pc := 4,  stack := [b + a, b + a, a], gasLeft := gas - 3 - 3 - 3 - 3 }
  let s5  : VmState := { pc := 5,  stack := [a, b + a, b + a], gasLeft := gas - 3 - 3 - 3 - 3 - 3 }
  let s6  : VmState := { pc := 6,  stack := [w256 0, b + a], gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 }
  let s7  : VmState := { pc := 7,  stack := [w256 13, w256 0, b + a], gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 }
  let s8  : VmState := { pc := 8,  stack := [b + a], gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 }
  let s9  : VmState := { pc := 9,  stack := [w256 0, b + a], gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 }
  let s10 : VmState := { pc := 10, stack := [], state := { memory := WordMap.empty.write (w256 0) (b + a) }, gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 - 3 }
  let s11 : VmState := { pc := 11, stack := [w256 32], state := { memory := WordMap.empty.write (w256 0) (b + a) }, gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 - 3 - 3 }
  let s12 : VmState := { pc := 12, stack := [w256 0, w256 32], state := { memory := WordMap.empty.write (w256 0) (b + a) }, gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 - 3 - 3 - 2 }
  let s13 : VmState := { pc := 12, stack := [], state := { memory := WordMap.empty.write (w256 0) (b + a) }, gasLeft := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 10 - 2 - 3 - 3 - 2 - 1, halted := true, returnWord := b + a }
  have h0  : step cfg progCheckedAdd s0  = .ok s1  := by simp [step, cfg, progCheckedAdd, s0, s1, baseGasCost, validateOpcode, dupStack, pushStack, HardforkConfig.ofHardfork, hg0]
  have h1  : step cfg progCheckedAdd s1  = .ok s2  := by simp [step, progCheckedAdd, s1, s2, baseGasCost, validateOpcode, swapStack, hg1]
  have h2  : step cfg progCheckedAdd s2  = .ok s3  := by simp [step, progCheckedAdd, s2, s3, baseGasCost, validateOpcode, hg2]
  have h3  : step cfg progCheckedAdd s3  = .ok s4  := by simp [step, cfg, progCheckedAdd, s3, s4, baseGasCost, validateOpcode, dupStack, pushStack, HardforkConfig.ofHardfork, hg3]
  have h4  : step cfg progCheckedAdd s4  = .ok s5  := by simp [step, progCheckedAdd, s4, s5, baseGasCost, validateOpcode, swapStack, hg4]
  have h5  : step cfg progCheckedAdd s5  = .ok s6  := by
    simp [step, progCheckedAdd, s5, s6, baseGasCost, validateOpcode, boolToWord, hg5]
    omega
  have h6  : step cfg progCheckedAdd s6  = .ok s7  := by simp [step, cfg, progCheckedAdd, s6, s7, baseGasCost, validateOpcode, pushStack, HardforkConfig.ofHardfork, hg6]
  have h7  : step cfg progCheckedAdd s7  = .ok s8  := by simp [step, progCheckedAdd, s7, s8, baseGasCost, validateOpcode, isZeroWord, hg7]
  have h8  : step cfg progCheckedAdd s8  = .ok s9  := by simp [step, cfg, progCheckedAdd, s8, s9, baseGasCost, validateOpcode, pushStack, HardforkConfig.ofHardfork, hg8]
  have h9  : step cfg progCheckedAdd s9  = .ok s10 := by simp [step, progCheckedAdd, s9, s10, baseGasCost, validateOpcode, hg9]
  have h10 : step cfg progCheckedAdd s10 = .ok s11 := by simp [step, cfg, progCheckedAdd, s10, s11, baseGasCost, validateOpcode, pushStack, HardforkConfig.ofHardfork, hg10]
  have h11 : step cfg progCheckedAdd s11 = .ok s12 := by simp [step, cfg, progCheckedAdd, s11, s12, baseGasCost, validateOpcode, pushStack, HardforkConfig.ofHardfork, hg11]
  have h12 : step cfg progCheckedAdd s12 = .ok s13 := by simp [step, progCheckedAdd, s12, s13, baseGasCost, validateOpcode, WordMap.read_write_eq, hg12]
  refine ⟨s13, ?_, rfl, hExact⟩
  change exec cfg progCheckedAdd 20 s0 = .ok s13
  unfold exec; simp only [s0, h0]
  unfold exec; simp only [s1, h1]
  unfold exec; simp only [s2, h2]
  unfold exec; simp only [s3, h3]
  unfold exec; simp only [s4, h4]
  unfold exec; simp only [s5, h5]
  unfold exec; simp only [s6, h6]
  unfold exec; simp only [s7, h7]
  unfold exec; simp only [s8, h8]
  unfold exec; simp only [s9, h9]
  unfold exec; simp only [s10, h10]
  unfold exec; simp only [s11, h11]
  unfold exec; simp only [s12, h12]
  unfold exec; rfl

end Evm.Vm.Proofs
