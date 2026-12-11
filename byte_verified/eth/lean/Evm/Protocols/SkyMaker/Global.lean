/-
  Evm/Protocols/SkyMaker/Global.lean — Formal Verification of Sky / MakerDAO (`dss`)
  Verbatim Lean 4 model of `vat.sol` (`frob`, `fork`, `grab`, `fold`, `heal`, `suck`, `move`),
  `dog.sol` (`bark` → `vat.grab`), and `pot.sol` (`drip` → `vat.suck`, `join`/`exit` → `vat.move`).
  Wrapper-free composition via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.SkyMaker
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Constants & Verbatim Signed Safe Math (`vat.sol:74-97`) -/
def WAD : Nat := 1000000000000000000          -- 10^18 (`dog.sol:110`)
def RAY : Nat := 1000000000000000000000000000 -- 10^27 (`vat.sol:102`, `pot.sol:84`)
@[inline] def addInt (x : Nat) (y : Int) : Option Nat := let z : Int := (x : Int) + y; if z < 0 then none else some z.toNat
@[inline] def subInt (x : Nat) (y : Int) : Option Nat := let z : Int := (x : Int) - y; if z < 0 then none else some z.toNat

theorem addInt_eq_some {x z : Nat} {y : Int} (h : addInt x y = some z) : (z : Int) = (x : Int) + y := by
  unfold addInt at h; dsimp only at h; (split at h <;> try contradiction); injection h with hEq; subst hEq; omega

theorem subInt_eq_some {x z : Nat} {y : Int} (h : subInt x y = some z) : (z : Int) = (x : Int) - y := by
  unfold subInt at h; dsimp only at h; (split at h <;> try contradiction); injection h with hEq; subst hEq; omega

/-! ### 2. Multi-Account MakerDAO Vat State (`vat.sol:44-65`) -/
inductive Acct where | alice | bob | vow | pot deriving DecidableEq, Repr, Inhabited

/-- `Vat.Ilk` (`vat.sol:44-50`). -/
structure Ilk where
  Art  : Nat := 0
  rate : Nat := RAY
  spot : Nat := 0
  line : Nat := 0
  dust : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- `Vat.Urn` (`vat.sol:51-54`). -/
structure Urn where
  ink : Nat := 0
  art : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Full multi-account `Vat` state (`vat.sol:56-65`). -/
structure MakerWorld where
  ilk       : Ilk := {}
  urns      : Acct → Urn := fun _ => {}
  gem       : Acct → Nat := fun _ => 0
  dai       : Acct → Nat := fun _ => 0
  sin       : Acct → Nat := fun _ => 0
  debt      : Nat := 0   -- Total Dai Issued    [rad]
  vice      : Nat := 0   -- Total Unbacked Dai  [rad]
  Line      : Nat := 0   -- Total Debt Ceiling  [rad]
  live      : Nat := 1   -- Active Flag
  collToken : TokenSpec := specWeth

@[inline] def updAcct {α : Type} (m : Acct → α) (k : Acct) (v : α) : Acct → α := fun x => if x == k then v else m x
/-- Exact ledger sums computed directly from account maps (zero ghost totals). -/
@[inline] def sumDai (s : MakerWorld) : Nat := s.dai .alice + s.dai .bob + s.dai .vow + s.dai .pot
@[inline] def sumSin (s : MakerWorld) : Nat := s.sin .alice + s.sin .bob + s.sin .vow + s.sin .pot
@[inline] def sumArt (s : MakerWorld) : Nat := (s.urns .alice).art + (s.urns .bob).art + (s.urns .vow).art + (s.urns .pot).art
/-- Vault safety (`vat.sol:163`, `dog.sol:181`): `urn.art * ilk.rate ≤ urn.ink * ilk.spot`. -/
@[inline] def isSafeVault (s : MakerWorld) (u : Acct) : Bool := decide ((s.urns u).art * s.ilk.rate ≤ (s.urns u).ink * s.ilk.spot)

/-! ### 3. Raw Subsystem A: CDP Vault Operations (`frob`, `fork`, `grab` — `vat.sol:143-220`) -/
inductive VaultAction where
  | frob (u v w : Acct) (dink dart : Int)
  | fork (src dst : Acct) (dink dart : Int)
  | grab (u v w : Acct) (dink dart : Int)
  deriving DecidableEq, Repr

def stepVault (s : MakerWorld) (act : VaultAction) : RuntimeResult MakerWorld :=
  match act with
  | .frob u v w dink dart => -- `vat.sol:143-180`
    if s.live ≠ 1 then .error (.Revert "Vat/not-live")
    else if s.ilk.rate = 0 then .error (.Revert "Vat/ilk-not-init")
    else
      match addInt (s.urns u).ink dink, addInt (s.urns u).art dart, addInt s.ilk.Art dart with
      | some ink', some art', some Art' =>
        let dtab : Int := (s.ilk.rate : Int) * dart
        let tab : Nat := s.ilk.rate * art'
        match addInt s.debt dtab, subInt (s.gem v) dink, addInt (s.dai w) dtab with
        | some debt', some gem', some dai' =>
          if !(dart ≤ 0 || (Art' * s.ilk.rate ≤ s.ilk.line && debt' ≤ s.Line)) then .error (.Revert "Vat/ceiling-exceeded") -- `vat.sol:161`
          else if !((dart ≤ 0 && dink ≥ 0) || tab ≤ ink' * s.ilk.spot) then .error (.Revert "Vat/not-safe")                 -- `vat.sol:163`
          else if !(art' = 0 || tab ≥ s.ilk.dust) then .error (.Revert "Vat/dust")                                          -- `vat.sol:173`
          else .ok { s with
            ilk := { s.ilk with Art := Art' }, urns := updAcct s.urns u { ink := ink', art := art' }
            gem := updAcct s.gem v gem', dai := updAcct s.dai w dai', debt := debt' }
        | _, _, _ => .error .ArithmeticOverflow
      | _, _, _ => .error .ArithmeticOverflow
  | .fork src dst dink dart => -- `vat.sol:182-205`
    match subInt (s.urns src).ink dink, subInt (s.urns src).art dart with
    | some uInk', some uArt' =>
      let urns1 := updAcct s.urns src { ink := uInk', art := uArt' }
      match addInt (urns1 dst).ink dink, addInt (urns1 dst).art dart with
      | some vInk', some vArt' =>
        let urns2 := updAcct urns1 dst { ink := vInk', art := vArt' }
        let uF := urns2 src; let vF := urns2 dst
        let utab := uF.art * s.ilk.rate; let vtab := vF.art * s.ilk.rate
        if !(utab ≤ uF.ink * s.ilk.spot) then .error (.Revert "Vat/not-safe-src")       -- `vat.sol:199`
        else if !(vtab ≤ vF.ink * s.ilk.spot) then .error (.Revert "Vat/not-safe-dst")  -- `vat.sol:200`
        else if !(utab ≥ s.ilk.dust || uF.art = 0) then .error (.Revert "Vat/dust-src") -- `vat.sol:203`
        else if !(vtab ≥ s.ilk.dust || vF.art = 0) then .error (.Revert "Vat/dust-dst") -- `vat.sol:204`
        else .ok { s with urns := urns2 }
      | _, _ => .error .ArithmeticOverflow
    | _, _ => .error .ArithmeticOverflow
  | .grab u v w dink dart => -- `vat.sol:207-220` (`Dog.bark` at `dog.sol:215-217`)
    match addInt (s.urns u).ink dink, addInt (s.urns u).art dart, addInt s.ilk.Art dart with
    | some ink', some art', some Art' =>
      let dtab : Int := (s.ilk.rate : Int) * dart
      match subInt (s.gem v) dink, subInt (s.sin w) dtab, subInt s.vice dtab with
      | some gem', some sin', some vice' =>
        .ok { s with
          ilk := { s.ilk with Art := Art' }, urns := updAcct s.urns u { ink := ink', art := art' }
          gem := updAcct s.gem v gem', sin := updAcct s.sin w sin', vice := vice' }
      | _, _, _ => .error .ArithmeticOverflow
    | _, _, _ => .error .ArithmeticOverflow

/-! ### 4. Raw Subsystem B: Rate, Settlement & Transfers (`fold`, `heal`, `suck`, `move` — `vat.sol:129-133, 223-245`) -/

inductive RateAction where
  | fold (u : Acct) (drate : Int)
  | heal (u : Acct) (rad : Nat)
  | suck (u v : Acct) (rad : Nat)
  | move (src dst : Acct) (rad : Nat)
  deriving DecidableEq, Repr

def stepRate (s : MakerWorld) (act : RateAction) : RuntimeResult MakerWorld :=
  match act with
  | .fold u drate => -- `vat.sol:238-245`
    if s.live ≠ 1 then .error (.Revert "Vat/not-live")
    else
      match addInt s.ilk.rate drate with
      | some rate' =>
        let rad : Int := (s.ilk.Art : Int) * drate
        match addInt (s.dai u) rad, addInt s.debt rad with
        | some dai', some debt' =>
          .ok { s with ilk := { s.ilk with rate := rate' }, dai := updAcct s.dai u dai', debt := debt' }
        | _, _ => .error .ArithmeticOverflow
      | none => .error .ArithmeticOverflow
  | .heal u rad => -- `vat.sol:223-229`
    if rad > s.sin u then .error .InsufficientBalance
    else if rad > s.dai u then .error .InsufficientBalance
    else if rad > s.vice then .error .InsufficientBalance
    else if rad > s.debt then .error .InsufficientBalance
    else .ok { s with sin := updAcct s.sin u (s.sin u - rad), dai := updAcct s.dai u (s.dai u - rad), vice := s.vice - rad, debt := s.debt - rad }
  | .suck u v rad => -- `vat.sol:230-235` (`Pot.drip` at `pot.sol:150`)
    .ok { s with sin := updAcct s.sin u (s.sin u + rad), dai := updAcct s.dai v (s.dai v + rad), vice := s.vice + rad, debt := s.debt + rad }
  | .move src dst rad => -- `vat.sol:129-133` (`Pot.join`/`exit` at `pot.sol:158,164`)
    if rad > s.dai src then .error .InsufficientBalance
    else let dai1 := updAcct s.dai src (s.dai src - rad); .ok { s with dai := updAcct dai1 dst (dai1 dst + rad) }

/-! ### 5. Fundamental Accounting Equation of MakerDAO & Wrapper-Free `compose2` Proof -/

/-- **Fundamental Accounting Equation of MakerDAO (`vat.sol`)**:
    `debt = sumDai`, `vice = sumSin`, `debt = Art * rate + vice`, and `Art = sumArt`. -/
def MakerInv (s : MakerWorld) : Prop :=
  s.debt = sumDai s ∧ s.vice = sumSin s ∧
  s.debt = s.ilk.Art * s.ilk.rate + s.vice ∧ s.ilk.Art = sumArt s

theorem stepVault_preserves (s : MakerWorld) (a : VaultAction) (s' : MakerWorld)
    (hInv : MakerInv s) (hStep : stepVault s a = .ok s') : MakerInv s' := by
  rcases hInv with ⟨hDebtDai, hViceSin, hFund, hArtSum⟩
  cases a with
  | frob u v w dink dart =>
    simp only [stepVault] at hStep; repeat (split at hStep <;> try contradiction)
    injection hStep with hEq; subst hEq
    have ha := addInt_eq_some ‹addInt (s.urns u).art dart = some _›
    have hA := addInt_eq_some ‹addInt s.ilk.Art dart = some _›
    have hd := addInt_eq_some ‹addInt s.debt _ = some _›
    have hdw := addInt_eq_some ‹addInt (s.dai w) _ = some _›
    have hMul := congrArg (· * (s.ilk.rate : Int)) hA
    rw [Int.add_mul, Int.mul_comm dart (s.ilk.rate : Int)] at hMul
    refine ⟨?_, hViceSin, ?_, ?_⟩
    · dsimp only [sumDai, updAcct] at hDebtDai ⊢; cases w <;> simp <;> omega
    · dsimp only; omega
    · dsimp only [sumArt, updAcct] at hArtSum ⊢; cases u <;> simp <;> omega
  | fork src dst dink dart =>
    simp only [stepVault] at hStep; repeat (split at hStep <;> try contradiction)
    injection hStep with hEq; subst hEq
    have hu := subInt_eq_some ‹subInt (s.urns src).art dart = some _›
    have hv := addInt_eq_some ‹addInt (updAcct s.urns src _ dst).art dart = some _›
    refine ⟨hDebtDai, hViceSin, hFund, ?_⟩
    dsimp only [sumArt, updAcct] at hArtSum hu hv ⊢; cases src <;> cases dst <;> simp at hu hv ⊢ <;> omega
  | grab u v w dink dart =>
    simp only [stepVault] at hStep; repeat (split at hStep <;> try contradiction)
    injection hStep with hEq; subst hEq
    have ha := addInt_eq_some ‹addInt (s.urns u).art dart = some _›
    have hA := addInt_eq_some ‹addInt s.ilk.Art dart = some _›
    have hs := subInt_eq_some ‹subInt (s.sin w) _ = some _›
    have hv := subInt_eq_some ‹subInt s.vice _ = some _›
    have hMul := congrArg (· * (s.ilk.rate : Int)) hA
    rw [Int.add_mul, Int.mul_comm dart (s.ilk.rate : Int)] at hMul
    refine ⟨hDebtDai, ?_, ?_, ?_⟩
    · dsimp only [sumSin, updAcct] at hViceSin ⊢; cases w <;> simp <;> omega
    · dsimp only; omega
    · dsimp only [sumArt, updAcct] at hArtSum ⊢; cases u <;> simp <;> omega

theorem stepRate_preserves (s : MakerWorld) (a : RateAction) (s' : MakerWorld)
    (hInv : MakerInv s) (hStep : stepRate s a = .ok s') : MakerInv s' := by
  rcases hInv with ⟨hDebtDai, hViceSin, hFund, hArtSum⟩
  cases a with
  | fold u drate =>
    simp only [stepRate] at hStep; repeat (split at hStep <;> try contradiction)
    injection hStep with hEq; subst hEq
    have hr := addInt_eq_some ‹addInt s.ilk.rate drate = some _›
    have hdu := addInt_eq_some ‹addInt (s.dai u) _ = some _›
    have hd := addInt_eq_some ‹addInt s.debt _ = some _›
    have hMul := congrArg ((s.ilk.Art : Int) * ·) hr
    rw [Int.mul_add] at hMul
    refine ⟨?_, hViceSin, ?_, hArtSum⟩
    · dsimp only [sumDai, updAcct] at hDebtDai ⊢; cases u <;> simp <;> omega
    · dsimp only; omega
  | heal u rad =>
    simp only [stepRate] at hStep; repeat (split at hStep <;> try contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨?_, ?_, ?_, hArtSum⟩
    · dsimp only [sumDai, updAcct] at hDebtDai ⊢; cases u <;> simp <;> omega
    · dsimp only [sumSin, updAcct] at hViceSin ⊢; cases u <;> simp <;> omega
    · dsimp only; omega
  | suck u v rad =>
    simp only [stepRate] at hStep; injection hStep with hEq; subst hEq
    refine ⟨?_, ?_, ?_, hArtSum⟩
    · dsimp only [sumDai, updAcct] at hDebtDai ⊢; cases v <;> simp <;> omega
    · dsimp only [sumSin, updAcct] at hViceSin ⊢; cases u <;> simp <;> omega
    · dsimp only; omega
  | move src dst rad =>
    simp only [stepRate] at hStep; split at hStep <;> try contradiction
    injection hStep with hEq; subst hEq
    refine ⟨?_, hViceSin, hFund, hArtSum⟩
    dsimp only [sumDai, updAcct] at hDebtDai ⊢; cases src <;> cases dst <;> simp <;> omega

/-- **Theorem (Fundamental Accounting Equation of MakerDAO — Wrapper-Free `compose2`)**:
    Across arbitrary interleavings of `frob`, `fork`, `grab`, `fold`, `heal`, `suck`, and `move`,
    `debt = sumDai`, `vice = sumSin`, `debt = Art * rate + vice`, and `Art = sumArt` hold inductively. -/
theorem maker_fundamental_equation_inductive (init : MakerWorld → Prop)
    (hInit : ∀ s, init s → MakerInv s) :
    ∀ s, Reachable (compose2 init stepVault stepRate) s → MakerInv s :=
  compose2_inductive_invariant init MakerInv stepVault stepRate
    hInit stepVault_preserves stepRate_preserves

/-! ### 6. Machine-Checked Real Seams / Counterexample Theorems -/

/-- **Counterexample Seam 1 (`fold` Stability-Fee Rate Jump Drives Safe Vault Unsafe)**:
    Governance/Jug `fold` (`vat.sol:238-245`) with `drate > 0` increases `ilk.rate`, driving
    `alice`'s previously safe vault below `spot` into `Dog.bark` liquidation (`dog.sol:181`). -/
theorem counterexample_maker_fold_drives_vault_unsafe :
    ∃ s₀ s₁ : MakerWorld, MakerInv s₀ ∧ isSafeVault s₀ .alice = true ∧
      stepRate s₀ (.fold .vow 1) = .ok s₁ ∧ MakerInv s₁ ∧ isSafeVault s₁ .alice = false := by
  let s₀ : MakerWorld := {
    ilk := { Art := 10, rate := 10, spot := 10, line := 1000, dust := 0 }
    urns := updAcct (fun _ => {}) .alice { ink := 10, art := 10 }
    dai := updAcct (fun _ => 0) .alice 100, debt := 100, vice := 0, Line := 1000, live := 1 }
  let s₁ : MakerWorld := { s₀ with
    ilk := { s₀.ilk with rate := 11 }, dai := updAcct s₀.dai .vow 10, debt := 110 }
  refine ⟨s₀, s₁, by simp [MakerInv, sumDai, sumSin, sumArt, updAcct, s₀], by simp [isSafeVault, updAcct, s₀],
    by simp [stepRate, addInt, s₀, s₁, updAcct],
    by simp [MakerInv, sumDai, sumSin, sumArt, updAcct, s₀, s₁], by simp [isSafeVault, updAcct, s₀, s₁]⟩

/-- **Counterexample Seam 2 (`Dog.bark` → `Vat.grab` Creates Unbacked Protocol Deficit `vice`)**:
    Confiscating an unsafe vault via `Vat.grab` (`vat.sol:207-220`, `dog.sol:215-217`) drops
    vault-backed debt `Art * rate` to 0 while `debt` remains 100 and `vice = sin[vow]` jumps to 100. -/
theorem counterexample_maker_grab_creates_unbacked_vice :
    ∃ s₀ s₁ : MakerWorld, MakerInv s₀ ∧ s₀.vice = 0 ∧
      stepVault s₀ (.grab .alice .bob .vow (-10) (-10)) = .ok s₁ ∧
      MakerInv s₁ ∧ s₁.vice > 0 ∧ s₁.ilk.Art * s₁.ilk.rate < s₁.debt := by
  let s₀ : MakerWorld := {
    ilk := { Art := 10, rate := 10, spot := 9, line := 1000, dust := 0 }
    urns := updAcct (fun _ => {}) .alice { ink := 10, art := 10 }
    dai := updAcct (fun _ => 0) .alice 100, debt := 100, vice := 0, Line := 1000, live := 1 }
  let s₁ : MakerWorld := { s₀ with
    ilk := { s₀.ilk with Art := 0 }, urns := updAcct s₀.urns .alice { ink := 0, art := 0 }
    gem := updAcct s₀.gem .bob 10, sin := updAcct s₀.sin .vow 100, vice := 100 }
  refine ⟨s₀, s₁, by simp [MakerInv, sumDai, sumSin, sumArt, updAcct, s₀], rfl,
    by simp [stepVault, addInt, subInt, s₀, s₁, updAcct],
    by simp [MakerInv, sumDai, sumSin, sumArt, updAcct, s₀, s₁], by decide, by decide⟩

end Evm.Protocols.SkyMaker
