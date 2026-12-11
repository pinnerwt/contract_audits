# Linux Kernel Proof-Obligation Catalog (`KPO-1` .. `KPO-6`)

Each proof obligation maps directly to real-world high-severity Linux kernel vulnerability classes (LPE, UAF, Slab OOB, Remote RCE/DoS). Attempting to prove the soundness theorem in Lean 4 (pure core, `BitVec 32`/`BitVec 64`/`Nat`, 0 `sorry`) immediately exposes any missing guard or unsound abstract transfer function as a concrete counterexample.

---

## KPO-1: eBPF Verifier Abstract-Domain Soundness (`kernel/bpf/verifier.c`, `tnum.c`)
- **Vulnerability Class**: Verifier miscalculates register bounds (e.g., proves `reg == 0` when runtime `reg == 1`) → arbitrary kernel OOB read/write → LPE.
- **What to Prove**:
  ```lean
  structure Tnum where
    value : BitVec 64
    mask  : BitVec 64

  def tnumMember (x : BitVec 64) (t : Tnum) : Prop :=
    (x &&& ~~~t.mask) = t.value ∧ (t.value &&& t.mask) = 0

  structure RegBounds where
    tnum : Tnum
    umin : BitVec 64
    umax : BitVec 64
    smin : Int
    smax : Int
    u32min : BitVec 32
    u32max : BitVec 32

  -- Soundness of every abstract ALU / shift / sync transfer function:
  theorem kpo1_ebpf_transfer_sound (x y : BitVec 64) (rx ry : RegBounds)
      (hx : InBounds x rx) (hy : InBounds y ry) :
      InBounds (concreteOp x y) (abstractOp rx ry)
  ```
- **Failure Signal**: `bv_decide` / `omega` fails on a signed/unsigned boundary (`INT64_MIN`, `0x8000_0000`, `subreg` sign-extension, `tnum_mul`/`tnum_or`/`tnum_arshift` sync) → flip to `∃ x y rx ry, InBounds x rx ∧ InBounds y ry ∧ ¬ InBounds (concreteOp x y) (abstractOp rx ry)`.

---

## KPO-2: Reference-Count & Object-Lifetime Conservation (`nf_tables`, `io_uring`, `net/sched`)
- **Vulnerability Class**: Use-After-Free (UAF) / Double-Free on error-exit, transaction-abort, or async-cancellation paths.
- **What to Prove**:
  ```lean
  structure ObjState where
    refcount : Nat
    livePtrs : Nat
    freed    : Bool

  -- Every transition (create, bind, deactivate, commit, abort, error_path) preserves:
  theorem kpo2_refcount_conserved (s : ObjState) (op : KernelOp)
      (hInv : s.freed = false → s.refcount ≥ s.livePtrs) :
      let s' := step s op
      (s'.freed = false → s'.refcount ≥ s'.livePtrs) ∧
      (s'.freed = true  → s'.livePtrs = 0)
  ```
- **Failure Signal**: An abort or error path decrements `refcount` without removing a live pointer (or frees twice) → counterexample traces the exact syscall sequence.

---

## KPO-3: Integer Width, Signedness & Allocation Bounds (`kmalloc` / `memcpy` / `nlattr`)
- **Vulnerability Class**: Heap / Slab Out-of-Bounds Write via `u32` wraparound, negative `int` cast to `size_t`, or missing header-size inclusion.
- **What to Prove**:
  ```lean
  theorem kpo3_alloc_covers_write (hdr count elemSz : Nat)
      (hValid : ValidInput hdr count elemSz) :
      ((hdr + count * elemSz) % 2^32) ≥ hdr + count * elemSz
  ```
- **Failure Signal**: Unchecked 32-bit multiplication/addition before `kmalloc`, or `int len < MAX` without `len >= 0` before `memcpy(..., (size_t)len)`.

---

## KPO-4: Double-Fetch & Lock-Invariant Preservation (`io_uring`, `copy_from_user`, `RCU`)
- **Vulnerability Class**: TOCTOU race where userspace mutates a shared buffer between validation and use, or concurrent syscall observes half-committed state.
- **What to Prove**:
  ```lean
  theorem kpo4_no_double_fetch (u1 u2 : UserBuf)
      (hVal : Validate (fetch1 u1)) :
      -- Kernel uses cached copy `k = fetch1 u1`, never re-reads `u2`
      UsedValue (execWithCache u1 u2) = fetch1 u1
  ```

---

## KPO-5: Capability & Namespace Isolation (`userns` / `CAP_NET_ADMIN` / `LSM`)
- **Vulnerability Class**: Unprivileged user inside `CLONE_NEWUSER` obtains `ns_capable(CAP_NET_ADMIN)` and mutates host-global state.
- **What to Prove**:
  ```lean
  theorem kpo5_global_mutation_requires_init_cap (caller : Cred) (op : Op)
      (hGlobal : MutatesHostGlobalState op) (hAllowed : CheckCap caller op = true) :
      caller.inInitUserNs = true ∧ caller.hasCapAdmin = true
  ```

---

## KPO-6: Parser Termination & No-Panic (`BUG_ON` / `div 0` / Infinite Loop)
- **Vulnerability Class**: Unprivileged network packet or Netlink message triggers `BUG_ON`, division by zero, or infinite loop (Kernel Panic / Remote DoS).
- **What to Prove**:
  ```lean
  theorem kpo6_parser_progress_and_no_div0 (rem len denom : Nat)
      (hLoop : rem > 0) (hParsed : ParseStep rem = some (len, denom)) :
      0 < len ∧ len ≤ rem ∧ 0 < denom
  ```
