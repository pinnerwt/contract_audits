/-
  Evm/Protocols/AngleTransmuter/Global.lean — Formal Model & Verification of Angle Protocol Transmuter
  Verbatim Solidity `^0.8.19` (`/home/pgi/trading/audits/evm-next145/angle/contracts/transmuter/`):
    - `Storage.sol:105-136`: `Collateral` (`isMintLive`, `isBurnLive`, `normalizedStables`, `stablecoinCap`, `onlyWhitelisted`) & `TransmuterStorage` (`isRedemptionLive`, `statusReentrant`, `normalizer`).
    - `facets/Swapper.sol:77-91, 183-276, 455-466, 555-592`: `swapExactInput`, `_swap` (`nonReentrant`, `_checkHardCaps`, `changeAmount` mulDivUp L197 / floor L218), `_applyFeeMint`/`_applyFeeBurn`.
    - `facets/Redeemer.sol:61-68, 103-223` & `libraries/LibGetters.sol:31-91`: `redeem`, `_quoteRedemptionCurve`, `_updateNormalizer`, `getCollateralRatio`.
    - `libraries/LibOracle.sol:45-123, 224-236` & `facets/SettersGuardian.sol:16-38` / `LibSetters.sol:160-219`: `readMint`, `readBurn` firewall, `getBurnOracle` `minRatio`, staleness, `togglePause`, `setStablecoinCap`.
-/
import Evm.Runtime.State
import Evm.Runtime.Composition
namespace Evm.Protocols.AngleTransmuter
open Evm.Vm Evm.Runtime

def BASE_9 : Nat := 1_000_000_000
def BASE_12 : Nat := 1_000_000_000_000
def BASE_18 : Nat := 1_000_000_000_000_000_000
def BASE_27 : Nat := 1_000_000_000_000_000_000_000_000_000
def MAX_BURN_FEE : Nat := 999_000_000
inductive CollateralId where | colA | colB deriving DecidableEq, Repr
structure CollateralState where
  reserve : Nat
  normalizedStables : Nat
  stablecoinCap : Nat
  isMintLive : Bool
  isBurnLive : Bool
  mintFeeBps9 : Nat
  burnFeeBps9 : Nat
  oracleSpot : Nat
  oracleTarget : Nat
  burnRatioDeviation : Nat
  oracleUpdatedAt : Nat
  oracleStalePeriod : Nat
  deriving DecidableEq, Repr
structure TransmuterWorld where
  colA : CollateralState
  colB : CollateralState
  normalizedStables : Nat
  normalizer : Nat
  agBalances : Address → Nat
  agTotalSupply : Nat
  isRedemptionLive : Bool
  penaltyFactor : Nat
  nowTs : Nat
  governor : Address
  guardian : Address
def getCol (s : TransmuterWorld) : CollateralId → CollateralState | .colA => s.colA | .colB => s.colB
def setCol (s : TransmuterWorld) (cid : CollateralId) (c : CollateralState) : TransmuterWorld :=
  match cid with | .colA => { s with colA := c } | .colB => { s with colB := c }
/-! ### Verbatim Oracle & Redemption Math (`LibOracle.sol`, `LibGetters.sol`, `Redeemer.sol`) -/
def oracleFresh (c : CollateralState) (nowTs : Nat) : Bool := c.oracleSpot > 0 && nowTs - c.oracleUpdatedAt ≤ c.oracleStalePeriod
def readMintOracle (c : CollateralState) (nowTs : Nat) : Option Nat := if !oracleFresh c nowTs then none else some (min c.oracleSpot c.oracleTarget)
def readBurnOracle (c : CollateralState) (nowTs : Nat) : Option (Nat × Nat) :=
  if !oracleFresh c nowTs then none
  else if c.oracleSpot * BASE_18 < c.oracleTarget * (BASE_18 - c.burnRatioDeviation) then some (c.oracleSpot, (c.oracleSpot * BASE_18) / c.oracleTarget)
  else if c.oracleSpot < c.oracleTarget then some (c.oracleTarget, BASE_18) else some (c.oracleSpot, BASE_18)
def getBurnOracle (s : TransmuterWorld) (cid : CollateralId) : Option (Nat × Nat) :=
  match readBurnOracle s.colA s.nowTs, readBurnOracle s.colB s.nowTs with
  | some (vA, rA), some (vB, rB) => match cid with | .colA => some (min rA rB, vA) | .colB => some (min rA rB, vB)
  | _, _ => none
def stablecoinsIssued (s : TransmuterWorld) : Nat := (s.normalizedStables * s.normalizer + BASE_27 - 1) / BASE_27
def collatRatio (s : TransmuterWorld) : Nat :=
  let totalCollat := (s.colA.oracleSpot * s.colA.reserve) / BASE_18 + (s.colB.oracleSpot * s.colB.reserve) / BASE_18
  let issued := stablecoinsIssued s
  if issued > 0 then (totalCollat * BASE_9 + issued - 1) / issued else BASE_9
def redeemPayout (bal amountBurnt issued cRatio penFactor : Nat) : Nat :=
  if cRatio ≥ BASE_9 then (amountBurnt * bal * BASE_9) / (issued * cRatio) else (amountBurnt * bal * penFactor) / (issued * BASE_9)
/-- **Pro-Rata Redemption Solvency Lemma (`Redeemer.sol:178-181`)**: `redeemPayout ≤ bal`. -/
theorem redeemPayout_le_reserve (bal amountBurnt issued cRatio penFactor : Nat) (hLe : amountBurnt ≤ issued) (hPen : penFactor ≤ BASE_9) :
    redeemPayout bal amountBurnt issued cRatio penFactor ≤ bal := by
  unfold redeemPayout; split
  · rename_i hCR; apply Nat.div_le_of_le_mul; have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right bal hLe) hCR
    have h2 : issued * bal * cRatio = issued * cRatio * bal := by rw [Nat.mul_assoc, Nat.mul_comm bal cRatio, ← Nat.mul_assoc]
    omega
  · apply Nat.div_le_of_le_mul; have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right bal hLe) hPen
    have h2 : issued * bal * BASE_9 = issued * BASE_9 * bal := by rw [Nat.mul_assoc, Nat.mul_comm bal BASE_9, ← Nat.mul_assoc]
    omega
/-! ### Raw Subsystems (Zero Wrapper Guards — Composed via `compose2`) -/
inductive UserAction where
  | mint (caller to : Address) (cid : CollateralId) (amountIn amountOutMin deadline : Nat)
  | burn (caller to : Address) (cid : CollateralId) (amountIn amountOutMin deadline : Nat)
  | redeem (caller to : Address) (amount minOutA minOutB deadline : Nat)
  deriving DecidableEq, Repr
inductive AdminOracleAction where
  | togglePause (caller : Address) (cid : CollateralId) (kind : Nat)
  | setStablecoinCap (caller : Address) (cid : CollateralId) (newCap : Nat)
  | setOracleSpot (cid : CollateralId) (newSpot updatedAt : Nat)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr
def applyMint (s : TransmuterWorld) (to : Address) (cid : CollateralId) (amtIn amtOut chg : Nat) : TransmuterWorld :=
  { setCol s cid { getCol s cid with reserve := (getCol s cid).reserve + amtIn, normalizedStables := (getCol s cid).normalizedStables + chg } with
    normalizedStables := s.normalizedStables + chg, agTotalSupply := s.agTotalSupply + amtOut, agBalances := fun a => if a == to then s.agBalances a + amtOut else s.agBalances a }
def applyBurn (s : TransmuterWorld) (caller : Address) (cid : CollateralId) (amtIn amtOut chg : Nat) : TransmuterWorld :=
  { setCol s cid { getCol s cid with reserve := (getCol s cid).reserve - amtOut, normalizedStables := (getCol s cid).normalizedStables - chg } with
    normalizedStables := s.normalizedStables - chg, agTotalSupply := s.agTotalSupply - amtIn, agBalances := fun a => if a == caller then s.agBalances a - amtIn else s.agBalances a }
def applyRedeem (s : TransmuterWorld) (caller : Address) (amount normDrop outA outB : Nat) : TransmuterWorld :=
  { s with colA := { s.colA with reserve := s.colA.reserve - outA }, colB := { s.colB with reserve := s.colB.reserve - outB },
           normalizer := s.normalizer - normDrop, agTotalSupply := s.agTotalSupply - amount, agBalances := fun a => if a == caller then s.agBalances a - amount else s.agBalances a }
def execMint (s : TransmuterWorld) (to : Address) (cid : CollateralId) (amtIn minOut dl : Nat) : RuntimeResult TransmuterWorld :=
  if dl != 0 && s.nowTs > dl then .error (.Revert "TooLate") else if !(getCol s cid).isMintLive then .error (.Revert "Paused")
  else match readMintOracle (getCol s cid) s.nowTs with
    | none => .error (.Revert "InvalidChainlinkRate")
    | some oVal => if (getCol s cid).mintFeeBps9 ≥ BASE_12 then .error (.Revert "InvalidSwap")
        else let amtOut := (((oVal * amtIn) / BASE_18) * BASE_9) / (BASE_9 + (getCol s cid).mintFeeBps9)
          if amtOut < minOut then .error (.Revert "TooSmallAmountOut") else if amtIn == 0 || amtOut == 0 then .ok s
          else if amtOut + ((getCol s cid).normalizedStables * s.normalizer) / BASE_27 > (getCol s cid).stablecoinCap then .error (.Revert "InvalidSwap")
          else .ok (applyMint s to cid amtIn amtOut ((amtOut * BASE_27 + s.normalizer - 1) / s.normalizer))

def execBurn (s : TransmuterWorld) (caller : Address) (cid : CollateralId) (amtIn minOut dl : Nat) : RuntimeResult TransmuterWorld :=
  if dl != 0 && s.nowTs > dl then .error (.Revert "TooLate") else if !(getCol s cid).isBurnLive then .error (.Revert "Paused")
  else if amtIn > s.agBalances caller || amtIn > s.agTotalSupply then .error (.Revert "InsufficientAgBalance")
  else match getBurnOracle s cid with
    | none => .error (.Revert "InvalidChainlinkRate")
    | some (minRat, oVal) => if (getCol s cid).burnFeeBps9 ≥ MAX_BURN_FEE then .error (.Revert "InvalidSwap")
        else let amtOut := ((((BASE_9 - (getCol s cid).burnFeeBps9) * amtIn) / BASE_9) * minRat) / oVal
          if amtOut < minOut then .error (.Revert "TooSmallAmountOut") else if amtIn == 0 || amtOut == 0 then .ok s
          else if amtOut > (getCol s cid).reserve then .error (.Revert "InvalidSwap")
          else let chg := (amtIn * BASE_27) / s.normalizer
            if chg > (getCol s cid).normalizedStables || chg > s.normalizedStables then .error (.Revert "ArithmeticUnderflow")
            else .ok (applyBurn s caller cid amtIn amtOut chg)

def execRedeem (s : TransmuterWorld) (caller : Address) (amt minA minB dl : Nat) : RuntimeResult TransmuterWorld :=
  if !s.isRedemptionLive then .error (.Revert "Paused") else if s.nowTs > dl then .error (.Revert "TooLate")
  else if amt > s.agBalances caller || amt > s.agTotalSupply then .error (.Revert "InsufficientAgBalance")
  else if !oracleFresh s.colA s.nowTs || !oracleFresh s.colB s.nowTs then .error (.Revert "InvalidChainlinkRate")
  else if stablecoinsIssued s == 0 || amt > stablecoinsIssued s || s.normalizedStables == 0 then .error (.Revert "TooBigAmountIn")
  else if (amt * BASE_27) / s.normalizedStables ≥ s.normalizer then .error (.Revert "NormalizerUnderflow")
  else let outA := redeemPayout s.colA.reserve amt (stablecoinsIssued s) (collatRatio s) s.penaltyFactor
       let outB := redeemPayout s.colB.reserve amt (stablecoinsIssued s) (collatRatio s) s.penaltyFactor
       if outA < minA || outB < minB then .error (.Revert "TooSmallAmountOut") else .ok (applyRedeem s caller amt ((amt * BASE_27) / s.normalizedStables) outA outB)

def stepUser (s : TransmuterWorld) (act : UserAction) : RuntimeResult TransmuterWorld := match act with
  | .mint _ to cid amtIn minOut dl => execMint s to cid amtIn minOut dl
  | .burn caller _ cid amtIn minOut dl => execBurn s caller cid amtIn minOut dl
  | .redeem caller _ amt minA minB dl => execRedeem s caller amt minA minB dl
def stepAdminOracle (s : TransmuterWorld) (act : AdminOracleAction) : RuntimeResult TransmuterWorld := match act with
  | .togglePause caller cid kind =>
      if caller != s.guardian then .error (.Revert "NotGuardian")
      else if kind == 0 then .ok (setCol s cid { getCol s cid with isMintLive := !(getCol s cid).isMintLive })
      else if kind == 1 then .ok (setCol s cid { getCol s cid with isBurnLive := !(getCol s cid).isBurnLive })
      else .ok { s with isRedemptionLive := !s.isRedemptionLive }
  | .setStablecoinCap caller cid newCap => if caller != s.guardian then .error (.Revert "NotGuardian") else .ok (setCol s cid { getCol s cid with stablecoinCap := newCap })
  | .setOracleSpot cid newSpot updatedAt => .ok (setCol s cid { getCol s cid with oracleSpot := newSpot, oracleUpdatedAt := updatedAt })
  | .advanceTime dt => .ok { s with nowTs := s.nowTs + dt }

/-! ### Global Invariant & Inductive Basket-Accounting Proof (`compose2_inductive_invariant`) -/
def initTransmuter (s : TransmuterWorld) : Prop :=
  s.colA.normalizedStables = 0 ∧ s.colB.normalizedStables = 0 ∧ s.normalizedStables = 0 ∧ s.normalizer = BASE_27 ∧
  s.agTotalSupply = 0 ∧ s.penaltyFactor ≤ BASE_9 ∧ s.colA.oracleTarget = BASE_18 ∧ s.colB.oracleTarget = BASE_18 ∧
  s.colA.burnRatioDeviation ≤ BASE_18 ∧ s.colB.burnRatioDeviation ≤ BASE_18
def GlobalInv (s : TransmuterWorld) : Prop :=
  s.normalizedStables = s.colA.normalizedStables + s.colB.normalizedStables ∧ s.normalizer > 0 ∧
  s.penaltyFactor ≤ BASE_9 ∧ s.colA.oracleTarget = BASE_18 ∧ s.colB.oracleTarget = BASE_18 ∧
  s.colA.burnRatioDeviation ≤ BASE_18 ∧ s.colB.burnRatioDeviation ≤ BASE_18

theorem stepUser_preserves_inv (s : TransmuterWorld) (act : UserAction) (s' : TransmuterWorld)
    (hInv : GlobalInv s) (hStep : stepUser s act = .ok s') :
    GlobalInv s' ∧ s'.governor = s.governor ∧ s'.guardian = s.guardian ∧ s'.penaltyFactor = s.penaltyFactor := by
  rcases hInv with ⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩
  cases act with
  | mint _ to cid amtIn minOut dl =>
      dsimp only [stepUser] at hStep; unfold execMint at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases hOr : readMintOracle (getCol s cid) s.nowTs <;> simp only [hOr] at hStep
      · contradiction
      · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; split at hStep
        · injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩
        · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hE; rw [← hE]
          cases cid <;> exact ⟨⟨by simp [applyMint, setCol, getCol]; omega, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩
  | burn caller _ cid amtIn minOut dl =>
      dsimp only [stepUser] at hStep; unfold execBurn at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      cases hOr : getBurnOracle s cid <;> simp only [hOr] at hStep
      · contradiction
      · rename_i p; rcases p with ⟨_, _⟩; dsimp only at hStep
        have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; split at hStep
        · injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩
        · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hUnd, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hE; rw [← hE]
          have hLe : (amtIn * BASE_27) / s.normalizer ≤ (getCol s cid).normalizedStables := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hUnd; omega
          cases cid <;> (simp only [getCol] at hLe; exact ⟨⟨by simp [applyBurn, setCol, getCol]; omega, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩)
  | redeem caller _ amt minA minB dl =>
      dsimp only [stepUser] at hStep; unfold execRedeem at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hND, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hE; rw [← hE]
      simp [GlobalInv, applyRedeem]; exact ⟨hSum, Nat.sub_pos_of_lt (Nat.lt_of_not_ge hND), hP, hTA, hTB, hDA, hDB⟩

theorem stepAdminOracle_preserves_inv (s : TransmuterWorld) (act : AdminOracleAction) (s' : TransmuterWorld)
    (hInv : GlobalInv s) (hStep : stepAdminOracle s act = .ok s') :
    GlobalInv s' ∧ s'.governor = s.governor ∧ s'.guardian = s.guardian ∧ s'.penaltyFactor = s.penaltyFactor := by
  rcases hInv with ⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩
  cases act with
  | togglePause _ cid _ =>
      dsimp only [stepAdminOracle] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; split at hStep
      · cases cid <;> (injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩)
      · split at hStep
        · cases cid <;> (injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩)
        · injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩
  | setStablecoinCap _ cid _ => dsimp only [stepAdminOracle] at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; cases cid <;> (injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩)
  | setOracleSpot cid _ _ => dsimp only [stepAdminOracle] at hStep; cases cid <;> (injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩)
  | advanceTime _ => dsimp only [stepAdminOracle] at hStep; injection hStep with hE; rw [← hE]; exact ⟨⟨hSum, hN, hP, hTA, hTB, hDA, hDB⟩, rfl, rfl, rfl⟩

def angleTransmuterSystem : EvmSystem TransmuterWorld (Action2 UserAction AdminOracleAction) :=
  compose2 initTransmuter stepUser stepAdminOracle
/-- **Theorem (a) — Basket Accounting & Normalizer Invariant (`compose2_inductive_invariant`)**. -/
theorem angle_transmuter_inductive_invariant : ∀ s, Reachable angleTransmuterSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initTransmuter GlobalInv stepUser stepAdminOracle
  · intro s ⟨hA, hB, hN, hNorm, _, hPen, hTA, hTB, hDA, hDB⟩; exact ⟨by omega, by rw [hNorm]; decide, hPen, hTA, hTB, hDA, hDB⟩
  · exact fun s a s' hI hS => (stepUser_preserves_inv s a s' hI hS).1
  · exact fun s a s' hI hS => (stepAdminOracle_preserves_inv s a s' hI hS).1

/-! ### Machine-Checked Counterexample Theorem (Real Audit Seams) -/
def sampleCol : CollateralState :=
  { reserve := 0, normalizedStables := 0, stablecoinCap := 10_000 * BASE_18, isMintLive := true, isBurnLive := true,
    mintFeeBps9 := 0, burnFeeBps9 := 0, oracleSpot := BASE_18, oracleTarget := BASE_18, burnRatioDeviation := 0, oracleUpdatedAt := 100, oracleStalePeriod := 3600 }
def sampleInit : TransmuterWorld :=
  { colA := sampleCol, colB := sampleCol, normalizedStables := 0, normalizer := BASE_27, agBalances := fun _ => 0,
    agTotalSupply := 0, isRedemptionLive := true, penaltyFactor := BASE_9, nowTs := 100, governor := addr 1, guardian := addr 2 }
/-- **Theorem (b) — Cross-Collateral Depeg Haircut, Stale-Oracle Halt & Instant Guardian Pause**
    (`LibOracle.sol:88-90, 106-123, 232`; `Swapper.sol:273-275`; `Redeemer.sol:112`; `LibSetters.sol:174-175`). -/
theorem counterexample_angle_depeg_haircut_and_stale_oracle_halt :
    ∃ (s1 s2 s3 s4 : TransmuterWorld) (alice : Address),
      Reachable angleTransmuterSystem s1 ∧ Reachable angleTransmuterSystem s2 ∧
      Reachable angleTransmuterSystem s3 ∧ Reachable angleTransmuterSystem s4 ∧
      stepUser s2 (.burn alice alice .colA (100 * BASE_18) (99 * BASE_18) 200) = .error (.Revert "TooSmallAmountOut") ∧
      stepUser s3 (.redeem alice alice (100 * BASE_18) 0 0 5000) = .error (.Revert "InvalidChainlinkRate") ∧
      stepUser s4 (.redeem alice alice (100 * BASE_18) 0 0 200) = .error (.Revert "Paused") := by
  let alice := addr 10; let bob := addr 11; let amt := 1000 * BASE_18; have hne : alice ≠ bob := by decide
  let sA := applyMint sampleInit alice .colA amt amt amt; let s1 := applyMint sA bob .colB amt amt amt
  let s2 := setCol s1 .colB { s1.colB with oracleSpot := BASE_18 / 2, oracleUpdatedAt := 100 }
  let s3 := { s2 with nowTs := s2.nowTs + 4000 }; let s4 := { s2 with isRedemptionLive := false }
  have hInit : initTransmuter sampleInit := ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
  have hsA : angleTransmuterSystem.step sampleInit (.a (.mint alice alice .colA amt 0 0)) = .ok sA := by
    simp [angleTransmuterSystem, compose2, stepUser, execMint, sampleInit, sampleCol, getCol, readMintOracle, oracleFresh, BASE_9, BASE_12, BASE_18, BASE_27, amt, sA]
  have hs1 : angleTransmuterSystem.step sA (.a (.mint bob bob .colB amt 0 0)) = .ok s1 := by
    have hNorm : sA.normalizer = BASE_27 := rfl; have hTs : sA.nowTs = 100 := rfl; have hColB : sA.colB = sampleCol := rfl
    simp [angleTransmuterSystem, compose2, stepUser, execMint, getCol, hColB, hTs, hNorm, sampleCol, readMintOracle, oracleFresh, BASE_9, BASE_12, BASE_18, BASE_27, amt, s1]
  have hs2 : angleTransmuterSystem.step s1 (.b (.setOracleSpot .colB (BASE_18 / 2) 100)) = .ok s2 := rfl
  have hs3 : angleTransmuterSystem.step s2 (.b (.advanceTime 4000)) = .ok s3 := rfl
  have hs4 : angleTransmuterSystem.step s2 (.b (.togglePause (addr 2) .colA 2)) = .ok s4 := by
    have hG : s2.guardian = addr 2 := rfl; have hR : s2.isRedemptionLive = true := rfl; simp [angleTransmuterSystem, compose2, stepAdminOracle, hG, hR, s4]
  have hr1 : Reachable angleTransmuterSystem s1 := Reachable.step (Reachable.step (Reachable.init hInit) hsA) hs1
  have hAmt : (decide (100 * BASE_18 > amt) || decide (100 * BASE_18 > amt + amt)) = false := Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  have hBal2 : s2.agBalances alice = amt := by simp [s2, s1, sA, applyMint, setCol, sampleInit, hne]
  have hSup2 : s2.agTotalSupply = amt + amt := by simp [s2, s1, sA, applyMint, setCol, sampleInit]
  have hA2 : s2.colA = { sampleCol with reserve := amt, normalizedStables := amt } := by simp [s2, s1, sA, applyMint, setCol, getCol, sampleInit, sampleCol]
  refine ⟨s1, s2, s3, s4, alice, hr1, Reachable.step hr1 hs2, Reachable.step (Reachable.step hr1 hs2) hs3, Reachable.step (Reachable.step hr1 hs2) hs4, ?_, ?_, ?_⟩
  · have hTs : s2.nowTs = 100 := rfl; have hDl : (200 != 0 && decide (100 > 200)) = false := by simp
    have hOr : getBurnOracle s2 .colA = some (BASE_18 / 2, BASE_18) := by
      have hB : s2.colB = { sampleCol with reserve := amt, normalizedStables := amt, oracleSpot := BASE_18 / 2, oracleUpdatedAt := 100 } := by simp [s2, s1, sA, applyMint, setCol, getCol, sampleInit, sampleCol]
      simp [getBurnOracle, readBurnOracle, hA2, hB, hTs, oracleFresh, sampleCol, BASE_18]
    have hFee : ¬(0 ≥ MAX_BURN_FEE) := by simp [MAX_BURN_FEE]
    have hOut : ((((BASE_9 - 0) * (100 * BASE_18)) / BASE_9) * (BASE_18 / 2)) / BASE_18 < 99 * BASE_18 := by simp [BASE_9, BASE_18]
    rw [stepUser, execBurn]; simp only [getCol, hA2, hTs, hBal2, hSup2, hOr, hDl, hAmt, hFee, hOut, sampleCol, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · have hBal3 : s3.agBalances alice = amt := hBal2; have hSup3 : s3.agTotalSupply = amt + amt := hSup2
    have hTs : s3.nowTs = 4100 := by simp [s3, s2, s1, sA, applyMint, setCol, sampleInit]
    have hR : s3.isRedemptionLive = true := rfl; have hDl : ¬(4100 > 5000) := by omega
    have hStale : oracleFresh s3.colA 4100 = false := by simp [s3, hA2, oracleFresh, sampleCol, BASE_18]
    rw [stepUser, execRedeem]; simp only [hR, hTs, hBal3, hSup3, hStale, hDl, hAmt, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_or, ↓reduceIte]
  · have hR : s4.isRedemptionLive = false := rfl; rw [stepUser, execRedeem]; simp only [hR, Bool.not_false, ↓reduceIte]
end Evm.Protocols.AngleTransmuter
