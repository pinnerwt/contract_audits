/-
  Solana/Protocols/SolanaPerpetuals/Global.lean — First-Principles Proofs & Counterexamples
  for Solana Labs Perpetuals Reference (`audits/solana-perpetuals/programs/perpetuals`).
  Instantiates all 3 Universal Laws (`NoRiskFreeExtraction`, `GlobalVaultSolvency`, `VaultLiveness`):
    - Proves 4 concrete counterexample theorems on the 1:1 verbatim `stepPerpsRaw` (SP-1..SP-4).
    - Proves all 3 Universal Laws on the minimally hardened `stepPerpsHardened`.
-/

import Solana.Protocols.SolanaPerpetuals.Shared

namespace Solana.Protocols.SolanaPerpetuals

open Solana.Runtime Solana.Ecosystem.FirstPrinciples

local macro "esplit" h:ident : tactic =>
  `(tactic| (have := (ite_err_eq_ok $h:ident).1; replace $h:ident := (ite_err_eq_ok $h:ident).2))

/-! ### 1. First-Principles Ecosystems -/

def isPermPerps (attacker : Pubkey) : PerpsAction → Prop
  | .setOraclePermissionless _ _ | .accrueInterest _ => True
  | .addLiquidity u _ _ | .removeLiquidity u _ _ => u = attacker
  | .openShort u _ _ _ _ _ | .closeShort u _ _ _ | .removeCollateral u _ _ _ => u = attacker

def netLiquidVal (u : Pubkey) (s : PerpsState) : Nat := s.userTok u 0 * 100 + s.userTok u 1

def lpNavCeil (u : Pubkey) (s : PerpsState) : Nat :=
  if s.lpSupply = 0 then 0 else (s.lpBal u * ownedAumUsd s + s.lpSupply - 1) / s.lpSupply

def totalNetVal (u : Pubkey) (s : PerpsState) : Nat :=
  s.userTok u 0 * 100 + s.userTok u 1 + lpNavCeil u s +
  (if (s.positions 0).active ∧ (s.positions 0).owner = u then (s.positions 0).collateralAmount else 0)

def mkRawEco (initPred : PerpsState → Prop) (attacker : Pubkey) : DeFiEcosystem PerpsState PerpsAction :=
  { sys := { init := initPred, step := stepPerpsRaw }, isPermissionless := isPermPerps attacker
    netValue := netLiquidVal
    vaultBal := fun s v => if v = 0 then s.c0.vaultBal else s.c1.vaultBal
    vaultLiabilities := fun s v => let c := if v = 0 then s.c0 else s.c1; c.assetsOwned + c.assetsCollateral + c.assetsProtocolFees
    maturedClaim := fun _ v s => if v = 1 then (s.positions 0).collateralAmount / 2 else 0
    receivedValue := fun u s s' => s'.userTok u 1 - s.userTok u 1 }

def mkHardenedEco (initPred : PerpsState → Prop) (attacker : Pubkey) : DeFiEcosystem PerpsState PerpsAction :=
  { sys := { init := initPred, step := stepPerpsHardened }
    isPermissionless := fun act => match act with
      | .openShort u pid _ _ _ _ | .closeShort u pid _ _ => u = attacker ∧ pid = 0
      | .removeCollateral _ pid _ _ => pid = 0
      | _ => isPermPerps attacker act
    netValue := totalNetVal
    vaultBal := fun s v => if v = 0 then s.c0.vaultBal else s.c1.vaultBal
    vaultLiabilities := fun s v => let c := if v = 0 then s.c0 else s.c1; c.assetsOwned + c.assetsCollateral + c.assetsProtocolFees
    maturedClaim := fun u v s =>
      if v = 1 ∧ (s.positions 0).active ∧ (s.positions 0).owner = u ∧ (s.positions 0).collateralAmount > 1
      then (s.positions 0).collateralAmount - 1 else 0
    receivedValue := fun u s s' => s'.userTok u 1 - s.userTok u 1 }

/-! ### 2. Machine-Checked Counterexamples on Verbatim `stepPerpsRaw` (SP-1..SP-4) -/

/-- **COUNTEREXAMPLE 1 (SP-1 — Law I `NoRiskFreeExtraction` Violated)**:
    Forged Ed25519 offsets in `set_custom_oracle_price_permissionless.rs:90-124` inflate SOL
    price 100→1000, letting `ATTACKER` deposit 1 SOL for 1000 LP and withdraw 1000 USDC (net +900)! -/
theorem counterexample_sp1_oracle_forgery_violates_noExtraction :
    let s0 : PerpsState := {
      c0 := { mint := MINT_SOL, isStable := false, oraclePrice := 100, assetsOwned := 0, vaultBal := 0 }
      c1 := { mint := MINT_USDC, isStable := true, oraclePrice := 1, assetsOwned := 1000, vaultBal := 1000 }
      lpSupply := 1000, lpBal := fun u => if u = VICTIM then 1000 else 0
      userTok := fun u c => if u = ATTACKER ∧ c = 0 then 1 else 0 }
    ¬ NoRiskFreeExtraction (mkRawEco (fun s => s = s0) ATTACKER) ATTACKER := by
  intro s0 hLaw; let eco := mkRawEco (fun s => s = s0) ATTACKER
  let forgedIx : Ed25519Ix := { pkIxIdx := 2, msgIxIdx := 2, headerPubkey := ORACLE_AUTH, headerPrice := 1000, verifiedByRuntime := true }
  let s1 := { s0 with c0 := { s0.c0 with oraclePrice := 1000 } }
  have h1 : eco.sys.step s0 (.setOraclePermissionless 0 forgedIx) = .ok s1 := by
    simp [eco, mkRawEco, stepPerpsRaw, PerpsState.getCustody, PerpsState.setCustody, s1, s0, forgedIx, ED25519_PROGRAM_ID, ORACLE_AUTH]
  let s2 : PerpsState := { (s1.setUserTok ATTACKER 0 0).setLp ATTACKER 1000 with c0 := { s1.c0 with assetsOwned := 1, vaultBal := 1 }, lpSupply := 2000 }
  have h2 : eco.sys.step s1 (.addLiquidity ATTACKER 0 1) = .ok s2 := by
    simp [eco, mkRawEco, stepPerpsRaw, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, poolAumUsd, collectiveShortInterestUsd, s2, s1, s0, ATTACKER, VICTIM]; exact ⟨rfl, rfl⟩
  let s3 : PerpsState := { (s2.setLp ATTACKER 0).setUserTok ATTACKER 1 1000 with c1 := { s2.c1 with assetsOwned := 0, vaultBal := 0 }, lpSupply := 1000 }
  have h3 : eco.sys.step s2 (.removeLiquidity ATTACKER 1 1000) = .ok s3 := by
    simp [eco, mkRawEco, stepPerpsRaw, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, poolAumUsd, collectiveShortInterestUsd, s3, s2, s1, s0, ATTACKER, VICTIM]; exact ⟨rfl, rfl⟩
  have hp1 : eco.isPermissionless (.setOraclePermissionless 0 forgedIx) := trivial
  have hp2 : eco.isPermissionless (.addLiquidity ATTACKER 0 1) := rfl
  have hp3 : eco.isPermissionless (.removeLiquidity ATTACKER 1 1000) := rfl
  have hLe := hLaw s0 s3 (Reachable.init rfl)
    (ReachablePermissionless.step (ReachablePermissionless.step (ReachablePermissionless.step ReachablePermissionless.refl hp1 h1) hp2 h2) hp3 h3)
  simp [mkRawEco, netLiquidVal, s3, s2, s1, s0, PerpsState.setUserTok, PerpsState.setLp, ATTACKER] at hLe

/-- **COUNTEREXAMPLE 2 (SP-2 — Law I `NoRiskFreeExtraction` Violated)**:
    `Custody::remove_position` (`state/custody.rs:550-553`) returns early when `c0.shortOpenPositions == 1`,
    leaving ghost `c1.shortBorrowSizeUsd = 1000` that accrues phantom interest in AUM (`pool.rs:773-776`),
    allowing `ATTACKER` to redeem 1000 LP for 1500 USDC (extracting 500 USDC from `VICTIM`)! -/
theorem counterexample_sp2_ghost_short_interest_violates_noExtraction :
    let s0 : PerpsState := {
      c0 := { mint := MINT_SOL, isStable := false, oraclePrice := 100 }
      c1 := { mint := MINT_USDC, isStable := true, oraclePrice := 1, assetsOwned := 2000, vaultBal := 2000 }
      lpSupply := 2000, lpBal := fun u => if u = VICTIM then 1000 else if u = ATTACKER then 1000 else 0
      userTok := fun u c => if u = ATTACKER ∧ c = 1 then 100 else 0 }
    ¬ NoRiskFreeExtraction (mkRawEco (fun s => s = s0) ATTACKER) ATTACKER := by
  intro s0 hLaw; let eco := mkRawEco (fun s => s = s0) ATTACKER
  let pos0 : PositionState := { active := true, owner := ATTACKER, isShort := true, collateralAmount := 100, lockedAmount := 1000, borrowSizeUsd := 1000, cumInterestSnapshot := 0 }
  let s1 : PerpsState := {
    (s0.setUserTok ATTACKER 1 0).setPos 0 pos0 with
    c0 := { s0.c0 with shortOpenPositions := 1 },
    c1 := { s0.c1 with assetsLocked := 1000, assetsCollateral := 100, vaultBal := 2100, shortOpenPositions := 1, shortBorrowSizeUsd := 1000 } }
  have h1 : eco.sys.step s0 (.openShort ATTACKER 0 100 1000 1000 0) = .ok s1 := by
    simp [eco, mkRawEco, stepPerpsRaw, feeCeil, PerpsState.setUserTok, PerpsState.setPos, s1, s0, pos0, ATTACKER]; rfl
  let s2 : PerpsState := { (s1.setUserTok ATTACKER 1 100).setPos 0 {} with c0 := { s1.c0 with shortOpenPositions := 0 }, c1 := { s1.c1 with assetsLocked := 0, assetsCollateral := 0, vaultBal := 2000 } }
  have h2 : eco.sys.step s1 (.closeShort ATTACKER 0 100 0) = .ok s2 := by
    simp [eco, mkRawEco, stepPerpsRaw, feeCeil, PerpsState.setUserTok, PerpsState.setPos, s2, s1, s0, pos0, ATTACKER]; rfl
  let s3 : PerpsState := { s2 with c1 := { s2.c1 with cumInterest := RATE_POWER } }
  have h3 : eco.sys.step s2 (.accrueInterest RATE_POWER) = .ok s3 := by
    simp [eco, mkRawEco, stepPerpsRaw, s3, s2, s1, s0]
  let s4 : PerpsState := { (s3.setLp ATTACKER 0).setUserTok ATTACKER 1 1600 with c1 := { s3.c1 with assetsOwned := 500, vaultBal := 500 }, lpSupply := 1000 }
  have h4 : eco.sys.step s3 (.removeLiquidity ATTACKER 1 1000) = .ok s4 := by
    simp [eco, mkRawEco, stepPerpsRaw, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, PerpsState.setPos, poolAumUsd, collectiveShortInterestUsd, RATE_POWER, s4, s3, s2, s1, s0, ATTACKER, VICTIM]
    exact ⟨rfl, rfl⟩
  have hp1 : eco.isPermissionless (.openShort ATTACKER 0 100 1000 1000 0) := rfl
  have hp2 : eco.isPermissionless (.closeShort ATTACKER 0 100 0) := rfl
  have hp3 : eco.isPermissionless (.accrueInterest RATE_POWER) := trivial
  have hp4 : eco.isPermissionless (.removeLiquidity ATTACKER 1 1000) := rfl
  have hLe := hLaw s0 s4 (Reachable.init rfl)
    (ReachablePermissionless.step (ReachablePermissionless.step (ReachablePermissionless.step (ReachablePermissionless.step ReachablePermissionless.refl hp1 h1) hp2 h2) hp3 h3) hp4 h4)
  simp [mkRawEco, netLiquidVal, s4, s3, s2, s1, s0, PerpsState.setUserTok, PerpsState.setLp, PerpsState.setPos, ATTACKER] at hLe

/-- **COUNTEREXAMPLE 3 (SP-3 — `assetsOwned ≥ assetsLocked` Solvency Invariant Broken)**:
    `close_position.rs:238-244` uses `check_available_amount` (`owned + collateral - locked >= pFee`),
    allowing `protocolFee` deduction to drive `assetsOwned < assetsLocked` (bricking all LP withdrawals)! -/
theorem counterexample_sp3_protocol_fee_breaks_owned_ge_locked :
    let pos0 : PositionState := { active := true, owner := ATTACKER, isShort := true, collateralAmount := 100, lockedAmount := 100, borrowSizeUsd := 100 }
    let s0 : PerpsState := {
      c0 := { mint := MINT_SOL, isStable := false, oraclePrice := 100, shortOpenPositions := 2, protocolShareBps := 2_500 }
      c1 := { mint := MINT_USDC, isStable := true, oraclePrice := 1, assetsOwned := 500, assetsLocked := 600, assetsCollateral := 200, vaultBal := 700, shortOpenPositions := 2, shortBorrowSizeUsd := 200 }
      positions := fun k => if k = 0 then pos0 else {} }
    ∃ s1, stepPerpsRaw s0 (.closeShort ATTACKER 0 100 400) = .ok s1 ∧ s1.c1.assetsOwned < s1.c1.assetsLocked := by
  intro pos0 s0
  let s1 : PerpsState := {
    (s0.setUserTok ATTACKER 1 100).setPos 0 {} with
    c0 := { s0.c0 with shortOpenPositions := 1 },
    c1 := { s0.c1 with assetsOwned := 400, assetsLocked := 500, assetsCollateral := 100, assetsProtocolFees := 100,
                       vaultBal := 600, shortOpenPositions := 1, shortBorrowSizeUsd := 100, shortCumInterestSnapshot := 0 } }
  refine ⟨s1, ?_, by simp [s1]⟩
  simp [stepPerpsRaw, feeCeil, BPS_POWER, s1, s0, pos0, PerpsState.setUserTok, PerpsState.setPos, ATTACKER]; rfl

/-- **COUNTEREXAMPLE 4 (SP-4 — Law III `VaultLiveness` Violated for Short Collateral)**:
    `remove_collateral.rs:28` constrains `receiving_account.mint == custody.mint` while line 204
    transfers from `collateral_custody_token_account` (`collateral_custody.mint`), permanently
    bricking `remove_collateral` for every short position (`MINT_SOL ≠ MINT_USDC`). -/
theorem counterexample_sp4_remove_collateral_bricked_for_shorts :
    let pos0 : PositionState := { active := true, owner := VICTIM, isShort := true, collateralAmount := 1000, lockedAmount := 500 }
    let s0 : PerpsState := {
      c0 := { mint := MINT_SOL, isStable := false, oraclePrice := 100 }
      c1 := { mint := MINT_USDC, isStable := true, oraclePrice := 1, assetsOwned := 1000, assetsCollateral := 1000, vaultBal := 2000 }
      positions := fun k => if k = 0 then pos0 else {} }
    ∀ rcvMint amt s', stepPerpsRaw s0 (.removeCollateral VICTIM 0 rcvMint amt) ≠ .ok s' := by
  intro pos0 s0 rcvMint amt s' hOk; unfold stepPerpsRaw at hOk; dsimp only at hOk; esplit hOk
  have h0 : rcvMint = MINT_SOL := Decidable.not_not.mp (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
  have h1 : rcvMint = MINT_USDC := Decidable.not_not.mp (ite_err_eq_ok hOk).1; rw [h0] at h1; cases h1

/-! ### 3. Algebraic LP-NAV Lemmas & All 3 Universal First-Principles Laws on `stepPerpsHardened` -/

private theorem ceil_div_le_iff {a b q : Nat} (hb : b > 0) : (a + b - 1) / b ≤ q ↔ a ≤ q * b := by
  have h2 : (q + 1) * b = q * b + b := by rw [Nat.add_mul, Nat.one_mul]
  constructor
  · intro h
    have hMul : ((a + b - 1) / b) * b ≤ q * b := Nat.mul_le_mul_right b h
    have hLt := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  · intro h
    have hLt : a + b - 1 < (q + 1) * b := by omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr hLt)

private theorem lpNavCeil_add_le {b A S d : Nat} (hB : b ≤ S) (_hA : A > 0) (hS : S > 0) :
    let dl := (d * S) / A; ((b + dl) * (A + d) + (S + dl) - 1) / (S + dl) ≤ (b * A + S - 1) / S + d := by
  intro dl; have hSDl : S + dl > 0 := Nat.add_pos_left hS dl; rw [ceil_div_le_iff hSDl]
  let q := (b * A + S - 1) / S; have hq : b * A ≤ q * S := (ceil_div_le_iff hS).mp (Nat.le_refl q)
  have hdl : dl * A ≤ d * S := Nat.div_mul_le_self (d * S) A
  have hKey : (b + dl) * (A + d) * S ≤ (q + d) * (S + dl) * S := by
    have h1 : (b + dl) * (A + d) * S ≤ (b * A + d * S) * (S + dl) := by
      have e1 : (b + dl) * (A + d) * S = b * A * S + b * d * S + dl * A * S + dl * d * S := by simp only [Nat.add_mul, Nat.mul_add]; omega
      have e2 : (b * A + d * S) * (S + dl) = b * A * S + b * A * dl + d * S * S + d * S * dl := by simp only [Nat.add_mul, Nat.mul_add]; omega
      let x := S - b; let y := d * S - dl * A
      have hx : S = b + x := (Nat.add_sub_of_le hB).symm; have hy : d * S = dl * A + y := (Nat.add_sub_of_le hdl).symm
      have h3 : b * d * S + dl * A * S ≤ b * A * dl + d * S * S := by
        have l1 : b * d * S + dl * A * S = b * (dl * A + y) + dl * A * (b + x) := by rw [Nat.mul_assoc, ← hy, ← hx]
        have r1 : b * A * dl + d * S * S = b * (dl * A) + (dl * A + y) * (b + x) := by rw [← hy, ← hx, Nat.mul_assoc, Nat.mul_comm A dl]
        rw [l1, r1]; simp only [Nat.mul_add, Nat.add_mul]
        have := Nat.mul_comm (dl * A) b; have := Nat.mul_comm y b; omega
      have h4 : dl * d * S = d * S * dl := by rw [Nat.mul_assoc, Nat.mul_comm dl (d * S)]
      omega
    have h2 : (b * A + d * S) * (S + dl) ≤ (q * S + d * S) * (S + dl) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hq _)
    have h3 : (q * S + d * S) * (S + dl) = (q + d) * (S + dl) * S := by rw [← Nat.add_mul, Nat.mul_right_comm]
    omega
  exact Nat.le_of_mul_le_mul_right hKey hS

private theorem lpNavCeil_rem_le {b A S dl r : Nat} (hB : b ≤ S) (hDl : dl ≤ b) (hS : S > dl)
    (hr : r * S ≤ A * dl) (hAr : r ≤ A) :
    ((b - dl) * (A - r) + (S - dl) - 1) / (S - dl) + r ≤ (b * A + S - 1) / S := by
  have hSPos : S > 0 := by omega
  let q := (b * A + S - 1) / S; have hq : b * A ≤ q * S := (ceil_div_le_iff hSPos).mp (Nat.le_refl q)
  have hrLeQ : r ≤ q := Nat.le_of_mul_le_mul_right
    (Nat.le_trans hr (Nat.le_trans (Nat.mul_le_mul_left A hDl) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm A b)) hq))) hSPos
  suffices h : ((b - dl) * (A - r) + (S - dl) - 1) / (S - dl) ≤ q - r by omega
  rw [ceil_div_le_iff (by omega : S - dl > 0)]
  have hKey : ((b - dl) * (A - r) + r * (S - dl)) * S ≤ q * (S - dl) * S := by
    let b' := b - dl; let A' := A - r; let x := S - b
    have hb : b = b' + dl := (Nat.sub_add_cancel hDl).symm; have hA : A = A' + r := (Nat.sub_add_cancel hAr).symm
    have hSx : S = b' + dl + x := by omega
    have hSDl_eq : S - dl = b' + x := by omega
    have h1 : (b' * A' + r * (b' + x)) * S ≤ (b' + dl) * (A' + r) * (b' + x) := by
      have eL : (b' * A' + r * (b' + x)) * S = b' * A' * S + b' * (r * S) + x * (r * S) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        rw [Nat.mul_left_comm r b' S, Nat.mul_left_comm r x S]; omega
      have hMul : x * (r * S) ≤ x * ((A' + r) * dl) := Nat.mul_le_mul_left x (by rw [← hA]; exact hr)
      have hEq : b' * A' * (b' + dl + x) + b' * (r * (b' + dl + x)) + x * ((A' + r) * dl) = (b' + dl) * (A' + r) * (b' + x) := by
        simp only [Nat.mul_add, Nat.add_mul]
        have : b' * A' * dl = dl * A' * b' := by rw [Nat.mul_comm b' A', Nat.mul_assoc, Nat.mul_comm b' dl, ← Nat.mul_assoc, Nat.mul_comm A' dl]
        have : b' * (r * dl) = dl * r * b' := by rw [Nat.mul_comm r dl, ← Nat.mul_assoc, Nat.mul_comm b' dl, Nat.mul_assoc, Nat.mul_comm b' r, ← Nat.mul_assoc]
        have : x * (A' * dl) = dl * A' * x := by rw [Nat.mul_comm A' dl, ← Nat.mul_assoc, Nat.mul_comm x dl, Nat.mul_assoc, Nat.mul_comm x A', ← Nat.mul_assoc]
        have : x * (r * dl) = dl * r * x := by rw [Nat.mul_comm r dl, ← Nat.mul_assoc, Nat.mul_comm x dl, Nat.mul_assoc, Nat.mul_comm x r, ← Nat.mul_assoc]
        have : b' * (r * b') = b' * r * b' := (Nat.mul_assoc b' r b').symm
        have : b' * (r * x) = b' * r * x := (Nat.mul_assoc b' r x).symm
        omega
      rw [eL, hSx] at *; have := Nat.add_le_add_left hMul (b' * A' * (b' + dl + x) + b' * (r * (b' + dl + x))); omega
    rw [hSDl_eq]; have h2 : (b' + dl) * (A' + r) * (b' + x) = b * A * (b' + x) := by rw [← hb, ← hA]
    have h3 : b * A * (b' + x) ≤ q * S * (b' + x) := Nat.mul_le_mul_right _ hq
    rw [Nat.mul_right_comm q (b' + x) S]
    exact Nat.le_trans h1 (by rw [h2]; exact h3)
  have h6 := Nat.le_of_mul_le_mul_right hKey hSPos
  have h7 : (q - r) * (S - dl) + r * (S - dl) = q * (S - dl) := by rw [← Nat.add_mul, Nat.sub_add_cancel hrLeQ]
  omega

private theorem lpNavCeil_inc_aum {b A S k : Nat} (hB : b ≤ S) (hS : S > 0) :
    (b * (A + k) + S - 1) / S ≤ (b * A + S - 1) / S + k := by
  rw [ceil_div_le_iff hS]; let q := (b * A + S - 1) / S
  have hq : b * A ≤ q * S := (ceil_div_le_iff hS).mp (Nat.le_refl q)
  have hk : b * k ≤ k * S := by rw [Nat.mul_comm k S]; exact Nat.mul_le_mul_right k hB
  rw [Nat.mul_add, Nat.add_mul]; exact Nat.add_le_add hq hk

/-- **LAW I (`NoRiskFreeExtraction`) PROVED** on `stepPerpsHardened`! -/
theorem hardened_noRiskFreeExtraction (initPred : PerpsState → Prop)
    (hInit : ∀ s, initPred s → HardenedInv s) :
    NoRiskFreeExtraction (mkHardenedEco initPred ATTACKER) ATTACKER := by
  let eco := mkHardenedEco initPred ATTACKER
  have hReach : ∀ s, Reachable eco.sys s → HardenedInv s :=
    inductive_invariant eco.sys HardenedInv hInit (fun _ _ _ hi hs => stepPerpsHardened_preserves hi hs)
  apply noRiskFreeExtraction_of_step eco HardenedInv ATTACKER hReach
    (fun _ _ _ hi hs => stepPerpsHardened_preserves hi hs)
  intro s act s' hInv hPerm hOk
  simp only [eco, mkHardenedEco] at hOk
  rcases hInv with ⟨hm0, hm1, hp0, hp1, hv0, hv1, hl0, hl1, hLp, hPos⟩
  have hAttLp : s.lpBal ATTACKER ≤ s.lpSupply := sumLe_single hLp ATTACKER
  cases act with
  | setOraclePermissionless cid ix =>
      unfold stepPerpsHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk
      injection hOk with hs'; subst hs'
      by_cases hc : cid = 0 <;> simp [eco, mkHardenedEco, totalNetVal, lpNavCeil, ownedAumUsd, PerpsState.setCustody, PerpsState.getCustody, hc]
  | addLiquidity user cid amountIn =>
      have hu : user = ATTACKER := hPerm; subst hu
      unfold stepPerpsHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; injection hOk with hs'
      have hCase : ∀ d : Nat, d > 0 →
          (if s.lpSupply + (if ownedAumUsd s = 0 then d else d * s.lpSupply / ownedAumUsd s) = 0 then 0
           else ((s.lpBal ATTACKER + (if ownedAumUsd s = 0 then d else d * s.lpSupply / ownedAumUsd s)) * (ownedAumUsd s + d) +
                 (s.lpSupply + (if ownedAumUsd s = 0 then d else d * s.lpSupply / ownedAumUsd s)) - 1) /
                (s.lpSupply + (if ownedAumUsd s = 0 then d else d * s.lpSupply / ownedAumUsd s))) ≤ lpNavCeil ATTACKER s + d := by
        intro d hd; by_cases hA0 : ownedAumUsd s = 0
        · simp only [hA0, ↓reduceIte, Nat.zero_add]
          have hSD : s.lpSupply + d > 0 := by omega
          simp only [Nat.ne_of_gt hSD, ↓reduceIte]
          have h1 : ((s.lpBal ATTACKER + d) * d + (s.lpSupply + d) - 1) / (s.lpSupply + d) ≤ d := by
            rw [ceil_div_le_iff hSD, Nat.mul_comm d (s.lpSupply + d)]; exact Nat.mul_le_mul_right d (by omega)
          omega
        · by_cases hS0 : s.lpSupply = 0
          · simp [hA0, hS0, lpNavCeil]
          · have hSD : s.lpSupply + d * s.lpSupply / ownedAumUsd s > 0 := Nat.add_pos_left (Nat.pos_of_ne_zero hS0) _
            simp only [hA0, hS0, ↓reduceIte, Nat.ne_of_gt hSD, lpNavCeil]
            exact lpNavCeil_add_le hAttLp (Nat.pos_of_ne_zero hA0) (Nat.pos_of_ne_zero hS0)
      by_cases hc : cid = 0
      · subst hc
        have hNewAum : ownedAumUsd s' = ownedAumUsd s + amountIn * 100 := by
          subst hs'; simp only [ownedAumUsd, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte, Nat.add_mul]; omega
        have hNav := hCase (amountIn * 100) (by omega); simp only [lpNavCeil] at hNav
        simp only [eco, mkHardenedEco, totalNetVal, lpNavCeil, hNewAum]
        subst hs'
        simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte, hp0, and_self, Nat.one_ne_zero, and_false] at *
        have : (s.userTok ATTACKER 0 - amountIn) * 100 + amountIn * 100 = s.userTok ATTACKER 0 * 100 := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      · have hc1 : cid = 1 := by omega
        subst hc1
        have hNewAum : ownedAumUsd s' = ownedAumUsd s + amountIn := by
          subst hs'; simp only [ownedAumUsd, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, Nat.one_ne_zero, ↓reduceIte]; omega
        have hNav := hCase amountIn (by omega); simp only [lpNavCeil] at hNav
        simp only [eco, mkHardenedEco, totalNetVal, lpNavCeil, hNewAum]
        subst hs'
        simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, Nat.one_ne_zero, Nat.zero_ne_one, and_false, and_self, ↓reduceIte, hp1, Nat.mul_one] at *
        omega
  | removeLiquidity user cid lpIn =>
      have hu : user = ATTACKER := hPerm; subst hu
      unfold stepPerpsHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'
      have hRemCase : ∀ r : Nat, r * s.lpSupply ≤ ownedAumUsd s * lpIn → r ≤ ownedAumUsd s →
          (if s.lpSupply - lpIn = 0 then 0 else ((s.lpBal ATTACKER - lpIn) * (ownedAumUsd s - r) + (s.lpSupply - lpIn) - 1) / (s.lpSupply - lpIn)) + r ≤ lpNavCeil ATTACKER s := by
        intro r hr hAr; by_cases hZ : s.lpSupply - lpIn = 0
        · simp only [hZ, ↓reduceIte, Nat.zero_add, lpNavCeil]
          have hSPos : s.lpSupply > 0 := by omega
          simp only [Nat.ne_of_gt hSPos, ↓reduceIte]
          have hB : s.lpBal ATTACKER = s.lpSupply := by omega
          have h2 : (s.lpSupply * ownedAumUsd s + s.lpSupply - 1) / s.lpSupply ≥ ownedAumUsd s := by
            have := Nat.mul_div_cancel_left (ownedAumUsd s) hSPos
            exact Nat.le_trans (by omega) (Nat.div_le_div_right (by omega : s.lpSupply * ownedAumUsd s ≤ s.lpSupply * ownedAumUsd s + s.lpSupply - 1))
          rw [hB]; omega
        · have hSPos : s.lpSupply > 0 := by omega
          simp only [hZ, ↓reduceIte, lpNavCeil, Nat.ne_of_gt hSPos]
          exact lpNavCeil_rem_le hAttLp (by omega) (by omega) hr hAr
      by_cases hc : cid = 0
      · subst hc
        let rAmt := ownedAumUsd s * lpIn / s.lpSupply / 100
        have hrMul : (rAmt * 100) * s.lpSupply ≤ ownedAumUsd s * lpIn := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ 100)) (Nat.div_mul_le_self _ _)
        have hNewAum : ownedAumUsd s' = ownedAumUsd s - rAmt * 100 := by
          subst hs'; simp only [ownedAumUsd, rAmt, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte, hp0, Nat.mul_sub_right_distrib] at *; omega
        have hNav := hRemCase (rAmt * 100) hrMul (by simp only [ownedAumUsd, rAmt, PerpsState.getCustody, ↓reduceIte, hp0] at *; omega); simp only [lpNavCeil] at hNav
        simp only [eco, mkHardenedEco, totalNetVal, lpNavCeil, hNewAum]
        subst hs'
        simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, ↓reduceIte, hp0, and_self, Nat.one_ne_zero, and_false] at *
        rw [Nat.add_mul]; omega
      · have hc1 : cid = 1 := by omega
        subst hc1
        let rAmt := ownedAumUsd s * lpIn / s.lpSupply
        have hrMul : rAmt * s.lpSupply ≤ ownedAumUsd s * lpIn := Nat.div_mul_le_self _ _
        have hNewAum : ownedAumUsd s' = ownedAumUsd s - rAmt := by
          subst hs'; simp only [ownedAumUsd, rAmt, PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, Nat.one_ne_zero, ↓reduceIte, hp1, Nat.div_one] at *; omega
        have hNav := hRemCase rAmt hrMul (by simp only [ownedAumUsd, rAmt, PerpsState.getCustody, Nat.one_ne_zero, ↓reduceIte, hp1, Nat.div_one] at *; omega); simp only [lpNavCeil] at hNav
        simp only [eco, mkHardenedEco, totalNetVal, lpNavCeil, hNewAum]
        subst hs'
        simp only [PerpsState.getCustody, PerpsState.setCustody, PerpsState.setUserTok, PerpsState.setLp, Nat.one_ne_zero, Nat.zero_ne_one, and_false, and_self, ↓reduceIte, hp1, Nat.div_one] at *
        omega
  | openShort user pid collatAmt lockedAmt borrowUsd feeAmt =>
      rcases hPerm with ⟨hu, hp⟩; subst hu; subst hp
      unfold stepPerpsHardened at hOk; dsimp only at hOk; esplit hOk; esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      simp only [eco, mkHardenedEco, totalNetVal, lpNavCeil, ownedAumUsd, PerpsState.setPos, PerpsState.setUserTok, Nat.zero_ne_one, and_false, and_self, ↓reduceIte] at *
      have hNewAum : s.c0.assetsOwned * 100 + (s.c1.assetsOwned + (feeAmt - feeCeil s.c0.protocolShareBps feeAmt)) = (s.c0.assetsOwned * 100 + s.c1.assetsOwned) + (feeAmt - feeCeil s.c0.protocolShareBps feeAmt) := by omega
      rw [hNewAum]; by_cases hS0 : s.lpSupply = 0
      · simp [hS0]; split <;> omega
      · simp only [hS0, ↓reduceIte]; have hNav := lpNavCeil_inc_aum hAttLp (Nat.pos_of_ne_zero hS0) (A := s.c0.assetsOwned * 100 + s.c1.assetsOwned) (k := feeAmt - feeCeil s.c0.protocolShareBps feeAmt); split <;> omega
  | closeShort user pid payoutAmt feeAmt =>
      rcases hPerm with ⟨hu, hp⟩; subst hu; subst hp
      unfold stepPerpsHardened at hOk; dsimp only at hOk
      have h1 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      esplit hOk; esplit hOk; injection hOk with hs'; subst hs'
      have hAct : (s.positions 0).active = true := by cases h : (s.positions 0).active with | false => exact absurd (Or.inr (Or.inl (by simp [h]))) h1 | true => rfl
      have hOwn : (s.positions 0).owner = ATTACKER := Decidable.byContradiction (fun hne => h1 (Or.inr (Or.inr (Or.inl hne))))
      simp only [eco, mkHardenedEco, totalNetVal, lpNavCeil, PerpsState.setPos, PerpsState.setUserTok, hAct, hOwn, Nat.zero_ne_one, and_false, and_self, ↓reduceIte, Bool.false_eq_true, false_and] at *
      by_cases hS0 : s.lpSupply = 0
      · simp [hS0]; omega
      · simp only [hS0, ↓reduceIte]
        have hAumLe : (s.c0.assetsOwned * 100 +
            if s.c1.assetsOwned + ((s.positions 0).collateralAmount - payoutAmt) ≥ s.c1.assetsLocked - (s.positions 0).lockedAmount + feeCeil s.c0.protocolShareBps feeAmt
            then s.c1.assetsOwned + ((s.positions 0).collateralAmount - payoutAmt) - feeCeil s.c0.protocolShareBps feeAmt
            else s.c1.assetsOwned + ((s.positions 0).collateralAmount - payoutAmt)) ≤ ownedAumUsd s + ((s.positions 0).collateralAmount - payoutAmt) := by
          simp only [ownedAumUsd]; split <;> omega
        have hMono : (s.lpBal ATTACKER * (s.c0.assetsOwned * 100 +
            if s.c1.assetsOwned + ((s.positions 0).collateralAmount - payoutAmt) ≥ s.c1.assetsLocked - (s.positions 0).lockedAmount + feeCeil s.c0.protocolShareBps feeAmt
            then s.c1.assetsOwned + ((s.positions 0).collateralAmount - payoutAmt) - feeCeil s.c0.protocolShareBps feeAmt
            else s.c1.assetsOwned + ((s.positions 0).collateralAmount - payoutAmt)) + s.lpSupply - 1) / s.lpSupply ≤
                     (s.lpBal ATTACKER * (ownedAumUsd s + ((s.positions 0).collateralAmount - payoutAmt)) + s.lpSupply - 1) / s.lpSupply :=
          Nat.div_le_div_right (by have := Nat.mul_le_mul_left (s.lpBal ATTACKER) hAumLe; omega)
        have hNav := lpNavCeil_inc_aum hAttLp (Nat.pos_of_ne_zero hS0) (A := ownedAumUsd s) (k := (s.positions 0).collateralAmount - payoutAmt)
        simp only [ownedAumUsd] at hMono hNav ⊢; omega
  | removeCollateral user pid rcvMint amt =>
      have hp : pid = 0 := hPerm; subst hp
      unfold stepPerpsHardened at hOk; dsimp only at hOk
      have h1 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      have h2 := (ite_err_eq_ok hOk).1; replace hOk := (ite_err_eq_ok hOk).2
      injection hOk with hs'; subst hs'
      by_cases hu : user = ATTACKER
      · subst hu
        have hAct : (s.positions 0).active = true := by cases h : (s.positions 0).active with | false => exact absurd (Or.inr (Or.inl (by simp [h]))) h1 | true => rfl
        have hOwn : (s.positions 0).owner = ATTACKER := Decidable.byContradiction (fun hne => h1 (Or.inr (Or.inr (Or.inl hne))))
        simp [eco, mkHardenedEco, totalNetVal, lpNavCeil, ownedAumUsd, PerpsState.setPos, PerpsState.setUserTok, hAct, hOwn]; omega
      · simp [eco, mkHardenedEco, totalNetVal, lpNavCeil, ownedAumUsd, PerpsState.setPos, PerpsState.setUserTok, Ne.symm hu]; split <;> omega
  | accrueInterest delta =>
      unfold stepPerpsHardened at hOk; injection hOk with hs'; subst hs'
      simp [eco, mkHardenedEco, totalNetVal, lpNavCeil, ownedAumUsd]

/-- **LAW II (`GlobalVaultSolvency`) PROVED** on `stepPerpsHardened`! -/
theorem hardened_globalVaultSolvency (initPred : PerpsState → Prop)
    (hInit : ∀ s, initPred s → HardenedInv s) :
    GlobalVaultSolvency (mkHardenedEco initPred ATTACKER) := by
  apply globalVaultSolvency_of_inv (mkHardenedEco initPred ATTACKER) HardenedInv hInit
    (fun _ _ _ hi hs => stepPerpsHardened_preserves hi hs)
  intro s v hInv; rcases hInv with ⟨_, _, _, _, hv0, hv1, _⟩
  by_cases hv : v = 0 <;> simp [mkHardenedEco, hv] <;> omega

/-- **LAW III (`VaultLiveness`) PROVED** on `stepPerpsHardened`! -/
theorem hardened_vaultLiveness (initPred : PerpsState → Prop)
    (hInit : ∀ s, initPred s → HardenedInv s) :
    VaultLiveness (mkHardenedEco initPred ATTACKER) (fun s => s.allowCollatWithdraw = true) := by
  apply vaultLiveness_of_inv (mkHardenedEco initPred ATTACKER) HardenedInv _ hInit
    (fun _ _ _ hi hs => stepPerpsHardened_preserves hi hs)
  intro s u v hInv hUnp hPos
  simp only [mkHardenedEco] at hPos ⊢
  split at hPos
  · rename_i hCond; rcases hCond with ⟨hv, hAct, hOwn, hGt⟩
    rcases hInv with ⟨_, hm1, _, _, _, hv1, _, _, _, hPosB⟩
    have hColLe : (s.positions 0).collateralAmount ≤ s.c1.assetsCollateral := by
      have := sumLe_single hPosB 0; simpa [posCollat, hAct] using this
    let amt := (s.positions 0).collateralAmount - 1
    let s1 := (s.setUserTok u 1 (s.userTok u 1 + amt)).setPos 0 { s.positions 0 with collateralAmount := (s.positions 0).collateralAmount - amt }
    let s' := { s1 with c1 := { s1.c1 with assetsCollateral := s1.c1.assetsCollateral - amt, vaultBal := s1.c1.vaultBal - amt } }
    refine ⟨.removeCollateral u 0 MINT_USDC amt, s', rfl, ?_, ?_⟩
    · unfold stepPerpsHardened; dsimp only
      have hG2 : ¬((s.positions 0).collateralAmount ≤ amt ∨ s.c1.assetsCollateral < amt ∨ s.c1.vaultBal < amt) := by omega
      have hAmt0 : amt ≠ 0 := by omega
      simp [hUnp, hAct, hOwn, hm1, hAmt0, hG2, s', s1]
    · simp [hv, hAct, hOwn, hGt, s', s1, PerpsState.setUserTok, PerpsState.setPos, amt]
  · omega

end Solana.Protocols.SolanaPerpetuals
