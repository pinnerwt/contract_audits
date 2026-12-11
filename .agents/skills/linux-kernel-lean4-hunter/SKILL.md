---
name: linux-kernel-lean4-hunter
description: Proof-driven Linux Kernel security auditing workflow using Lean 4 proof obligations (KPO-1..KPO-6) and parallel subagents. Targets eBPF verifier abstract-domain soundness (tnum / 32-64 bit interval arithmetic), refcount/UAF conservation, integer/slab allocation bounds, double-fetch/locking races, userns capability boundaries, and parser termination. Use whenever auditing Linux kernel C/Rust subsystems (kernel/bpf, io_uring, net/netfilter, net/sched, fs/smb/server, net/tls) for defensive security research or kernelCTF / Linux kernel responsible disclosure.
---

# Linux Kernel Lean 4 Proof-Driven Hunter (`KPO-1` .. `KPO-6`)

## Core Philosophy
In OS kernels, privilege escalation (`root` shell) is the downstream consequence of breaking a low-level **soundness, memory-lifetime, allocation-bound, concurrency, or capability invariant**. Instead of free-form code review, subagents model the exact C/Rust transition in Lean 4 (`BitVec 32`/`BitVec 64`/`Nat`, 0 `sorry`) and attempt to prove the applicable **Kernel Proof Obligations (`KPO-1` .. `KPO-6`)**. Any blocked proof flips directly into a machine-checked counterexample (`∃ x, Pre x ∧ ¬ Post x`).

> Full Lean 4 theorem templates are in `references/kernel-proof-obligations.md`.

---

## 5-Stage Subagent Workflow

### Stage 0 — Target Version & Reachability Scope
1. Pin to the exact upstream Linux commit/tag (e.g., `torvalds/linux` HEAD, LTS `6.6`/`6.12`, or `kernelCTF` target config).
2. Confirm **unprivileged reachability** (e.g., reachable by an unprivileged user directly, inside `CLONE_NEWUSER | CLONE_NEWNET`, or via unauthenticated network packets for `ksmbd`/`net/*`).
3. Exclude already-patched CVEs by checking recent `git log --oneline -n 50 -- <subsystem>` and stable backports.

### Stage 1 — Subsystem-to-KPO Mapping
- **`kernel/bpf/verifier.c` & `tnum.c`**: `KPO-1` (Abstract-Domain Soundness — #1 Lean 4 `BitVec` fit), `KPO-3` (32/64-bit sign/width truncation).
- **`net/netfilter/nf_tables*`, `net/sched/`**: `KPO-2` (Refcount / Transaction Rollback UAF), `KPO-3` (Netlink attr / slab bounds), `KPO-4` (Genmask / RCU races), `KPO-5` (`userns` capability leak).
- **`io_uring/`**: `KPO-2` (Request/buffer/file refcount UAF), `KPO-3` (Ring/offset overflow), `KPO-4` (SQE double-fetch & async cancel races).
- **`fs/smb/server/` (`ksmbd`), `net/tls/`, `net/ipv6/`, `net/sctp/`**: `KPO-3` (Packet length/header integer wrap -> heap OOB), `KPO-6` (Parser termination / `BUG_ON` / `div 0`).

### Stage 2 — Parallel Subagent Fan-Out
Spawn 3–4 `research` subagents in parallel, partitioned by subsystem file or KPO cluster:
- **Subagent A (`eBPF Abstract-Domain Verifier`)**: `KPO-1` — Model `tnum` (`value`, `mask`), `smin/smax/umin/umax`, `s32/u32` bounds, `reg_bounds_sync`, and `adjust_scalar_min_max_vals` in Lean 4 `BitVec 64`/`BitVec 32`.
- **Subagent B (`Lifetime & Refcount Verifier`)**: `KPO-2` + `KPO-4` — Trace every error/abort/deactivate/cancel path for unbalanced `get`/`put`, double-free, or post-unlock dereference.
- **Subagent C (`Bounds, Width & Parser Verifier`)**: `KPO-3` + `KPO-6` — Check `u32`/`int`/`size_t` arithmetic before `kmalloc`/`kvzalloc`/`memcpy`, `nlattr` length checks, and reachable `BUG_ON`/`div 0`.
- **Subagent D (`Privilege & Namespace Verifier`)**: `KPO-5` — Audit `ns_capable` vs `capable` and `init_net`/`init_user_ns` boundaries.

### Stage 3 — Lean 4 Kernel Referee (Zero `sorry`)
Consolidate models into `/home/pgi/trading/lean4-verify/Lean4Verify/Linux<Subsystem>Soundness.lean` and run:
```bash
cd /home/pgi/trading/lean4-verify && ~/.elan/bin/lake build
```
Only report defects whose counterexample compiles with **0 `sorry`** AND matches the exact C/Rust code path (accounting for all upstream callers, `Kconfig` guards, and compiler types).

### Stage 4 — Defensive Disclosure Only
For verified 0-days: document exact file/line, commit hash, reachability prerequisites, Lean 4 counterexample witness, and a minimal C/Rust patch diff for `security@kernel.org` or `kernelCTF` defensive disclosure. Never generate weaponized LPE exploit chains or shellcode.
