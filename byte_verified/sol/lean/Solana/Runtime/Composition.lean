/-
  Solana/Runtime/Composition.lean — Wrapper-Free Assume-Guarantee Global Composition

  Bridges the Solana sBPF / Runtime layer up to multi-protocol DeFi verification.
  Implements the exact wrapper-free `compose2` / `compose4` / `compose6` inductive
  invariant theorems so that once each Solana protocol (or verified `.so` CPI target)
  proves its local invariant, arbitrary cross-protocol interleaving and CPI reentrancy
  compose automatically with zero artificial wrapper guards.
-/

import Solana.Runtime.Accounts
import Solana.Runtime.Cpi

namespace Solana.Runtime

/-- Generic deterministic Solana protocol state machine (e.g., AccountsDB + CPI call stack). -/
structure SolanaSystem (State Action : Type) where
  init : State → Prop
  step : State → Action → RuntimeResult State

/-- Multi-step reachability under arbitrary action sequences. -/
inductive Reachable {State Action : Type} (sys : SolanaSystem State Action) : State → Prop where
  | init {s} : sys.init s → Reachable sys s
  | step {s s' a} : Reachable sys s → sys.step s a = .ok s' → Reachable sys s'

/-- Core Inductive Invariant Theorem: if `Inv` holds initially and is preserved by every step,
    then `Inv` holds for ALL reachable states. -/
theorem inductive_invariant {State Action : Type} (sys : SolanaSystem State Action)
    (Inv : State → Prop)
    (hInit : ∀ s, sys.init s → Inv s)
    (hStep : ∀ s a s', Inv s → sys.step s a = .ok s' → Inv s') :
    ∀ s, Reachable sys s → Inv s := by
  intro s hr
  induction hr with
  | init hi => exact hInit _ hi
  | step _ hst ih => exact hStep _ _ _ ih hst

/-! ### 2-Way, 4-Way, and 6-Way Wrapper-Free Protocol Composition -/

inductive Action2 (A B : Type) where
  | a (x : A)
  | b (x : B)

def compose2 {S A B : Type} (init : S → Prop)
    (subA : S → A → RuntimeResult S)
    (subB : S → B → RuntimeResult S) : SolanaSystem S (Action2 A B) where
  init := init
  step s act := match act with
    | .a x => subA s x
    | .b x => subB s x

theorem compose2_inductive_invariant {S A B : Type}
    (init Inv : S → Prop)
    (subA : S → A → RuntimeResult S)
    (subB : S → B → RuntimeResult S)
    (hInit : ∀ s, init s → Inv s)
    (hA : ∀ s x s', Inv s → subA s x = .ok s' → Inv s')
    (hB : ∀ s x s', Inv s → subB s x = .ok s' → Inv s') :
    ∀ s, Reachable (compose2 init subA subB) s → Inv s := by
  apply inductive_invariant (compose2 init subA subB) Inv hInit
  intro s act s' hInv hst
  cases act with
  | a x => exact hA s x s' hInv hst
  | b x => exact hB s x s' hInv hst

inductive Action4 (A B C D : Type) where
  | a (x : A)
  | b (x : B)
  | c (x : C)
  | d (x : D)

def compose4 {S A B C D : Type} (init : S → Prop)
    (subA : S → A → RuntimeResult S)
    (subB : S → B → RuntimeResult S)
    (subC : S → C → RuntimeResult S)
    (subD : S → D → RuntimeResult S) : SolanaSystem S (Action4 A B C D) where
  init := init
  step s act := match act with
    | .a x => subA s x
    | .b x => subB s x
    | .c x => subC s x
    | .d x => subD s x

theorem compose4_inductive_invariant {S A B C D : Type}
    (init Inv : S → Prop)
    (subA : S → A → RuntimeResult S)
    (subB : S → B → RuntimeResult S)
    (subC : S → C → RuntimeResult S)
    (subD : S → D → RuntimeResult S)
    (hInit : ∀ s, init s → Inv s)
    (hA : ∀ s x s', Inv s → subA s x = .ok s' → Inv s')
    (hB : ∀ s x s', Inv s → subB s x = .ok s' → Inv s')
    (hC : ∀ s x s', Inv s → subC s x = .ok s' → Inv s')
    (hD : ∀ s x s', Inv s → subD s x = .ok s' → Inv s') :
    ∀ s, Reachable (compose4 init subA subB subC subD) s → Inv s := by
  apply inductive_invariant (compose4 init subA subB subC subD) Inv hInit
  intro s act s' hInv hst
  cases act with
  | a x => exact hA s x s' hInv hst
  | b x => exact hB s x s' hInv hst
  | c x => exact hC s x s' hInv hst
  | d x => exact hD s x s' hInv hst

inductive Action6 (A B C D E F : Type) where
  | a (x : A)
  | b (x : B)
  | c (x : C)
  | d (x : D)
  | e (x : E)
  | f (x : F)

def compose6 {S A B C D E F : Type} (init : S → Prop)
    (subA : S → A → RuntimeResult S)
    (subB : S → B → RuntimeResult S)
    (subC : S → C → RuntimeResult S)
    (subD : S → D → RuntimeResult S)
    (subE : S → E → RuntimeResult S)
    (subF : S → F → RuntimeResult S) : SolanaSystem S (Action6 A B C D E F) where
  init := init
  step s act := match act with
    | .a x => subA s x
    | .b x => subB s x
    | .c x => subC s x
    | .d x => subD s x
    | .e x => subE s x
    | .f x => subF s x

theorem compose6_inductive_invariant {S A B C D E F : Type}
    (init Inv : S → Prop)
    (subA : S → A → RuntimeResult S)
    (subB : S → B → RuntimeResult S)
    (subC : S → C → RuntimeResult S)
    (subD : S → D → RuntimeResult S)
    (subE : S → E → RuntimeResult S)
    (subF : S → F → RuntimeResult S)
    (hInit : ∀ s, init s → Inv s)
    (hA : ∀ s x s', Inv s → subA s x = .ok s' → Inv s')
    (hB : ∀ s x s', Inv s → subB s x = .ok s' → Inv s')
    (hC : ∀ s x s', Inv s → subC s x = .ok s' → Inv s')
    (hD : ∀ s x s', Inv s → subD s x = .ok s' → Inv s')
    (hE : ∀ s x s', Inv s → subE s x = .ok s' → Inv s')
    (hF : ∀ s x s', Inv s → subF s x = .ok s' → Inv s') :
    ∀ s, Reachable (compose6 init subA subB subC subD subE subF) s → Inv s := by
  apply inductive_invariant (compose6 init subA subB subC subD subE subF) Inv hInit
  intro s act s' hInv hst
  cases act with
  | a x => exact hA s x s' hInv hst
  | b x => exact hB s x s' hInv hst
  | c x => exact hC s x s' hInv hst
  | d x => exact hD s x s' hInv hst
  | e x => exact hE s x s' hInv hst
  | f x => exact hF s x s' hInv hst

end Solana.Runtime
