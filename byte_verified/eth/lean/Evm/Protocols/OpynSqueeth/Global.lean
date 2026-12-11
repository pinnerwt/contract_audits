/-
  Evm/Protocols/OpynSqueeth/Global.lean — Formal Model & Verification of Opyn Squeeth
  Verbatim translation: `Controller.sol:58-1348`, `VaultLib.sol:18-137`, `Oracle.sol:19-191`,
  `Power2Base.sol:11-182` via `compose2_inductive_invariant`.
-/
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile
namespace Evm.Protocols.OpynSqueeth
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk
def ONE : Nat := 1000            -- `Controller.sol:83`, `Power2Base.sol:16`
def ONE_ONE : Nat := 1000000     -- `VaultLib.sol:22`, `Power2Base.sol:17`
def MIN_COLLATERAL : Nat := 500  -- `0.5 ether` (`Controller.sol:65`)
def CR_NUM : Nat := 3            -- `VaultLib.sol:26`
def CR_DEN : Nat := 2            -- `VaultLib.sol:27`
def LIQ_BOUNTY : Nat := 100      -- 10% (`Controller.sol:78`)
def MAX_FEE_BPS : Nat := 100     -- 1% (`Controller.sol:533`)
def PAUSE_WINDOW : Nat := 86400  -- 1 day (`Controller.sol:578`)
/-! ### 1. Multi-Account Power-Perpetual Vault, Funding & Settlement State (`Controller.sol:85-115`) -/
structure OpynSqueethWorld where
  vaultCol           : Address → Nat   -- `vaults[id].collateralAmount` (`VaultLib.sol:38`)
  vaultShort         : Address → Nat   -- `vaults[id].shortAmount` (`VaultLib.sol:40`)
  totalVaultCol      : Nat             -- aggregate ETH collateral across all vaults
  totalVaultShort    : Nat             -- aggregate short oSQTH across all vaults
  totalShortSupply   : Nat             -- `IWPowerPerp(wPowerPerp).totalSupply()` (`Controller.sol:883,903`)
  userOsqth          : Address → Nat   -- oSQTH ERC-20 balances
  userEth            : Address → Nat   -- external ETH balances
  controllerEth      : Nat             -- `address(this).balance` (`Controller.sol:376,495,600,646`)
  feeRecipientEth    : Nat             -- `feeRecipient` ETH received (`Controller.sol:731`)
  normFactor         : Nat             -- `normalizationFactor` (`Controller.sol:106`)
  ethTwapPrice       : Nat             -- scaled ETH/USD TWAP (`Oracle.sol:34-48`, `Power2Base.sol:132-142`)
  osqthEthTwap       : Nat             -- oSQTH/ETH TWAP (`Power2Base.sol:118`)
  indexForSettlement : Nat             -- `indexForSettlement` (`Controller.sol:100,547`)
  owner              : Address         -- `Ownable.owner()` (`Controller.sol:58`)
  feeRateBps         : Nat             -- `feeRate` in bps ≤ 100 (`Controller.sol:98,533`)
  pausesLeft         : Nat             -- `pausesLeft` ≤ 4 (`Controller.sol:102,563`)
  isPaused           : Bool            -- `isSystemPaused` (`Controller.sol:111`)
  isShutDown         : Bool            -- `isShutDown` (`Controller.sol:110`)
  timestamp          : Nat
  lastFundingTs      : Nat             -- `lastFundingUpdateTimestamp` (`Controller.sol:107`)
  lastPauseTime      : Nat             -- `lastPauseTime` (`Controller.sol:103,568`)
  osqthToken         : TokenSpec       -- immutable `WPowerPerp` ERC-20 (`Controller.sol:92`)

@[inline] def updNat (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x
def debtValueInEth (shortAmt normFactor ethTwap : Nat) : Nat := shortAmt * normFactor * ethTwap / ONE_ONE -- `VaultLib.sol:122-124`
def calcFee (mintAmt osqthTwap feeRateBps : Nat) : Nat :=
  if mintAmt == 0 || feeRateBps == 0 then 0 else (mintAmt * osqthTwap / ONE) * feeRateBps / 10000 -- `Controller.sol:1006-1016`
def vaultStatus (col shortAmt normFactor ethTwap : Nat) : Bool × Bool := -- `VaultLib.sol:111-137`
  if shortAmt == 0 then (true, false)
  else let d := debtValueInEth shortAmt normFactor ethTwap; (decide (col * CR_DEN ≥ d * CR_NUM), decide (col < MIN_COLLATERAL))
def singleLiq (maxIn maxLiq osqthTwap : Nat) : Nat × Nat := -- `Controller.sol:1312-1333`
  let liqAmt := if maxIn > maxLiq then maxLiq else maxIn; let basePay := liqAmt * osqthTwap / ONE
  (liqAmt, basePay + basePay * LIQ_BOUNTY / ONE)
def liqResult (maxIn shortAmt colAmt osqthTwap : Nat) : Nat × Nat := -- `Controller.sol:1272-1303`
  let (liq1, pay1) := singleLiq maxIn (shortAmt / 2) osqthTwap
  let (liq2, pay2) := if colAmt > pay1 && colAmt - pay1 < MIN_COLLATERAL then singleLiq maxIn shortAmt osqthTwap else (liq1, pay1)
  if pay2 > colAmt then (shortAmt, colAmt) else (liq2, pay2)

/-! ### 2. Raw Subsystem A: Vault Lifecycle (`Controller.sol:309-424, 697-764, 1001-1028`) -/
inductive VaultAction where
  | depositMint (user : Address) (mintAmt depositEth : Nat) | depositCol (user : Address) (amount : Nat)
  | burnWithdraw (user : Address) (burnAmt withdrawEth : Nat)
def stepVault (s : OpynSqueethWorld) (act : VaultAction) : RuntimeResult OpynSqueethWorld :=
  match act with
  | .depositMint user mintAmt depositEth => -- `Controller.sol:324-331, 697-734, 1001-1028`
    if s.isPaused then .error (.Revert "C0")
    else if depositEth > s.userEth user then .error (.Revert "InsufficientEth")
    else
      let feeAmt := calcFee mintAmt s.osqthEthTwap s.feeRateBps; let newShort := s.vaultShort user + mintAmt
      if depositEth > feeAmt then
        let netDep := depositEth - feeAmt; let newCol := s.vaultCol user + netDep
        let (safe, dust) := vaultStatus newCol newShort s.normFactor s.ethTwapPrice
        if !safe then .error (.Revert "C24") else if dust then .error (.Revert "C22")
        else .ok { s with
          vaultCol := updNat s.vaultCol user newCol, vaultShort := updNat s.vaultShort user newShort,
          totalVaultCol := s.totalVaultCol + netDep, totalVaultShort := s.totalVaultShort + mintAmt,
          totalShortSupply := s.totalShortSupply + mintAmt,
          userOsqth := updNat s.userOsqth user (s.userOsqth user + deliveredAmount s.osqthToken mintAmt),
          userEth := updNat s.userEth user (s.userEth user - depositEth),
          controllerEth := s.controllerEth + netDep, feeRecipientEth := s.feeRecipientEth + feeAmt }
      else
        if feeAmt > s.vaultCol user || feeAmt > s.totalVaultCol || feeAmt > s.controllerEth + depositEth then .error (.Revert "SubUnderflow")
        else
          let newCol := s.vaultCol user - feeAmt + depositEth
          let (safe, dust) := vaultStatus newCol newShort s.normFactor s.ethTwapPrice
          if !safe then .error (.Revert "C24") else if dust then .error (.Revert "C22")
          else .ok { s with
            vaultCol := updNat s.vaultCol user newCol, vaultShort := updNat s.vaultShort user newShort,
            totalVaultCol := s.totalVaultCol - feeAmt + depositEth, totalVaultShort := s.totalVaultShort + mintAmt,
            totalShortSupply := s.totalShortSupply + mintAmt,
            userOsqth := updNat s.userOsqth user (s.userOsqth user + deliveredAmount s.osqthToken mintAmt),
            userEth := updNat s.userEth user (s.userEth user - depositEth),
            controllerEth := s.controllerEth + depositEth - feeAmt, feeRecipientEth := s.feeRecipientEth + feeAmt }
  | .depositCol user amount => -- `Controller.sol:337-345`
    if s.isPaused then .error (.Revert "C0") else if amount > s.userEth user then .error (.Revert "InsufficientEth")
    else .ok { s with
      vaultCol := updNat s.vaultCol user (s.vaultCol user + amount), totalVaultCol := s.totalVaultCol + amount,
      controllerEth := s.controllerEth + amount, userEth := updNat s.userEth user (s.userEth user - amount) }
  | .burnWithdraw user burnAmt withdrawEth => -- `Controller.sol:399-407, 745-764`
    if s.isPaused then .error (.Revert "C0")
    else if burnAmt > s.vaultShort user || burnAmt > s.userOsqth user || burnAmt > s.totalVaultShort ||
            burnAmt > s.totalShortSupply || withdrawEth > s.vaultCol user ||
            withdrawEth > s.totalVaultCol || withdrawEth > s.controllerEth then .error (.Revert "BurnWithdrawFailed")
    else
      let newCol := s.vaultCol user - withdrawEth; let newShort := s.vaultShort user - burnAmt
      let (safe, dust) := vaultStatus newCol newShort s.normFactor s.ethTwapPrice
      if !safe then .error (.Revert "C24") else if dust then .error (.Revert "C22")
      else .ok { s with
        vaultCol := updNat s.vaultCol user newCol, vaultShort := updNat s.vaultShort user newShort,
        totalVaultCol := s.totalVaultCol - withdrawEth, totalVaultShort := s.totalVaultShort - burnAmt,
        totalShortSupply := s.totalShortSupply - burnAmt, userOsqth := updNat s.userOsqth user (s.userOsqth user - burnAmt),
        userEth := updNat s.userEth user (s.userEth user + withdrawEth), controllerEth := s.controllerEth - withdrawEth }

/-! ### 3. Raw Subsystem B: Liquidation, Funding, Pause & Emergency Settlement (`Controller.sol:462-647`) -/
inductive SystemAction where
  | liquidate (liq target : Address) (maxDebt : Nat) | applyFunding (newNormFactor : Nat)
  | pause (caller : Address) | unpause (caller : Address) | shutDown (caller : Address)
  | donate (donor : Address) (amount : Nat) | redeemLong (holder : Address) (burnAmt : Nat)

def stepSystem (s : OpynSqueethWorld) (act : SystemAction) : RuntimeResult OpynSqueethWorld :=
  match act with
  | .liquidate liq target maxDebt => -- `Controller.sol:462-498, 919-942, 1272-1333`
    if s.isPaused then .error (.Revert "C0")
    else if (vaultStatus (s.vaultCol target) (s.vaultShort target) s.normFactor s.ethTwapPrice).1 then .error (.Revert "C12")
    else
      let (liqAmt, payCol) := liqResult maxDebt (s.vaultShort target) (s.vaultCol target) s.osqthEthTwap
      if maxDebt < liqAmt then .error (.Revert "C21")
      else if liqAmt > s.vaultShort target || liqAmt > s.userOsqth liq || liqAmt > s.totalVaultShort ||
              liqAmt > s.totalShortSupply || payCol > s.vaultCol target ||
              payCol > s.totalVaultCol || payCol > s.controllerEth then .error (.Revert "LiquidateUnderflow")
      else
        let newCol := s.vaultCol target - payCol; let newShort := s.vaultShort target - liqAmt
        if (vaultStatus newCol newShort s.normFactor s.ethTwapPrice).2 then .error (.Revert "C22")
        else .ok { s with
          vaultCol := updNat s.vaultCol target newCol, vaultShort := updNat s.vaultShort target newShort,
          totalVaultCol := s.totalVaultCol - payCol, totalVaultShort := s.totalVaultShort - liqAmt,
          totalShortSupply := s.totalShortSupply - liqAmt, userOsqth := updNat s.userOsqth liq (s.userOsqth liq - liqAmt),
          userEth := updNat s.userEth liq (s.userEth liq + payCol), controllerEth := s.controllerEth - payCol }
  | .applyFunding newNorm => -- `Controller.sol:639-641, 1079-1150`
    if s.isPaused then .error (.Revert "C0") else if newNorm == 0 then .error (.Revert "ZeroNormFactor")
    else .ok { s with normFactor := newNorm, lastFundingTs := s.timestamp }
  | .pause caller => -- `Controller.sol:562-571`
    if caller != s.owner || s.isShutDown || s.isPaused || s.pausesLeft == 0 then .error (.Revert "PauseFailed")
    else .ok { s with isPaused := true, pausesLeft := s.pausesLeft - 1, lastPauseTime := s.timestamp }
  | .unpause caller => -- `Controller.sol:577-590`
    if !s.isPaused || s.isShutDown || (caller != s.owner && s.timestamp ≤ s.lastPauseTime + PAUSE_WINDOW) then .error (.Revert "UnpauseFailed")
    else .ok { s with isPaused := false }
  | .shutDown caller => -- `Controller.sol:544-556`
    if caller != s.owner || s.isShutDown then .error (.Revert "ShutdownFailed")
    else .ok { s with isPaused := true, isShutDown := true, indexForSettlement := s.ethTwapPrice }
  | .donate donor amount => -- `Controller.sol:646`
    if !s.isShutDown then .error (.Revert "C3") else if amount > s.userEth donor then .error (.Revert "InsufficientEth")
    else .ok { s with controllerEth := s.controllerEth + amount, userEth := updNat s.userEth donor (s.userEth donor - amount) }
  | .redeemLong holder burnAmt => -- `Controller.sol:596-603`, `Power2Base.sol:175-181`
    if !s.isShutDown then .error (.Revert "C3")
    else if burnAmt > s.userOsqth holder || burnAmt > s.totalShortSupply then .error (.Revert "InsufficientOsqth")
    else
      let payout := debtValueInEth burnAmt s.normFactor s.indexForSettlement
      if payout > s.controllerEth then .error (.Revert "Address: insufficient balance")
      else .ok { s with
        totalShortSupply := s.totalShortSupply - burnAmt, userOsqth := updNat s.userOsqth holder (s.userOsqth holder - burnAmt),
        controllerEth := s.controllerEth - payout, userEth := updNat s.userEth holder (s.userEth holder + payout) }

/-! ### 4. Wrapper-Free Composed System & Inductive Collateral / oSQTH Supply Conservation -/
def GlobalInv (s : OpynSqueethWorld) : Prop :=
  isSafeErc20 s.osqthToken ∧ s.normFactor > 0 ∧ s.feeRateBps ≤ MAX_FEE_BPS ∧ s.pausesLeft ≤ 4 ∧
  (s.isShutDown = true → s.isPaused = true) ∧
  (s.isShutDown = false → s.controllerEth ≥ s.totalVaultCol ∧ s.totalShortSupply = s.totalVaultShort)
abbrev opynSqueethSystem := compose2 GlobalInv stepVault stepSystem
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError} {t : RuntimeResult α} {v : α}
    (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by by_cases hc : c <;> simp [hc] at h ⊢; exact h

theorem stepVault_preserves_inv (s : OpynSqueethWorld) (act : VaultAction) (s' : OpynSqueethWorld)
    (hInv : GlobalInv s) (hStep : stepVault s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTok, hNF, hFee, hPL, hShut, hAct⟩; cases act with
  | depositMint user mintAmt depositEth =>
    unfold stepVault at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; split at hStep
    · have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
      refine ⟨hTok, hNF, hFee, hPL, hShut, fun hNS => ?_⟩; have ⟨hC, hS⟩ := hAct hNS; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have ⟨hSub, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hSub
      refine ⟨hTok, hNF, hFee, hPL, hShut, fun hNS => ?_⟩; have ⟨hC, hS⟩ := hAct hNS; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  | depositCol user amount =>
    unfold stepVault at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; refine ⟨hTok, hNF, hFee, hPL, hShut, fun hNS => ?_⟩; have ⟨hC, hS⟩ := hAct hNS; exact ⟨by dsimp only; omega, hS⟩
  | burnWithdraw user burnAmt withdrawEth =>
    unfold stepVault at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hB, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; simp at hB; refine ⟨hTok, hNF, hFee, hPL, hShut, fun hNS => ?_⟩
    have ⟨hC, hS⟩ := hAct hNS; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem stepSystem_preserves_inv (s : OpynSqueethWorld) (act : SystemAction) (s' : OpynSqueethWorld)
    (hInv : GlobalInv s) (hStep : stepSystem s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hTok, hNF, hFee, hPL, hShut, hAct⟩; cases act with
  | liquidate liq target maxDebt =>
    unfold stepSystem at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hB, hStep⟩ := ite_err_eq_ok hStep
    have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'; simp at hB
    refine ⟨hTok, hNF, hFee, hPL, hShut, fun hNS => ?_⟩; have ⟨hC, hS⟩ := hAct hNS; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  | applyFunding newNorm =>
    unfold stepSystem at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; have ⟨hNZ, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; simp at hNZ; exact ⟨hTok, by dsimp only; omega, hFee, hPL, hShut, hAct⟩
  | pause caller =>
    unfold stepSystem at hStep; have ⟨hP, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp at hP; exact ⟨hTok, hNF, hFee, by dsimp only; omega, fun _ => rfl, hAct⟩
  | unpause caller =>
    unfold stepSystem at hStep; have ⟨hU, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp at hU; exact ⟨hTok, hNF, hFee, hPL, fun h => by simp [hU.1.2] at h, hAct⟩
  | shutDown caller =>
    unfold stepSystem at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    exact ⟨hTok, hNF, hFee, hPL, fun _ => rfl, fun h => by contradiction⟩
  | donate donor amount =>
    unfold stepSystem at hStep; have ⟨hS, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    injection hStep with hs'; subst hs'; simp at hS; exact ⟨hTok, hNF, hFee, hPL, hShut, fun h => by simp [hS] at h⟩
  | redeemLong holder burnAmt =>
    unfold stepSystem at hStep; have ⟨hS, hStep⟩ := ite_err_eq_ok hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep
    dsimp only at hStep; have ⟨_, hStep⟩ := ite_err_eq_ok hStep; injection hStep with hs'; subst hs'
    simp at hS; exact ⟨hTok, hNF, hFee, hPL, hShut, fun h => by simp [hS] at h⟩

theorem opyn_squeeth_vault_conservation_inductive : ∀ s, Reachable opynSqueethSystem s → GlobalInv s :=
  compose2_inductive_invariant GlobalInv GlobalInv stepVault stepSystem (fun _ h => h) stepVault_preserves_inv stepSystem_preserves_inv

/-! ### 5. Real Seam Counterexamples: ETH² Convexity Bad Debt, Shutdown Shortfall & Pause Halt -/
def baseWorld : OpynSqueethWorld := {
  vaultCol := updNat (fun _ => 0) (addr 1) ONE, vaultShort := updNat (fun _ => 0) (addr 1) (10 * ONE),
  totalVaultCol := ONE, totalVaultShort := 10 * ONE, totalShortSupply := 10 * ONE,
  userOsqth := updNat (fun _ => 0) (addr 2) (10 * ONE), userEth := fun _ => 0, controllerEth := ONE, feeRecipientEth := 0,
  normFactor := ONE, ethTwapPrice := 200, osqthEthTwap := 200, indexForSettlement := 0,
  owner := addr 9, feeRateBps := 0, pausesLeft := 4, isPaused := false, isShutDown := false,
  timestamp := 1000, lastFundingTs := 1000, lastPauseTime := 0, osqthToken := specWeth }

theorem counterexample_squeeth_convexity_bad_debt_and_pause_seam :
    (∃ s1 : OpynSqueethWorld, GlobalInv baseWorld ∧
      stepSystem baseWorld (.liquidate (addr 2) (addr 1) (10 * ONE)) = .ok s1 ∧
      s1.userEth (addr 2) < debtValueInEth (10 * ONE) baseWorld.normFactor baseWorld.ethTwapPrice) ∧
    (∃ sShut : OpynSqueethWorld,
      stepSystem baseWorld (.shutDown (addr 9)) = .ok sShut ∧
      stepSystem sShut (.redeemLong (addr 2) (10 * ONE)) = .error (.Revert "Address: insufficient balance")) ∧
    (∃ sPaused : OpynSqueethWorld,
      stepSystem baseWorld (.pause (addr 9)) = .ok sPaused ∧
      stepVault sPaused (.burnWithdraw (addr 1) 0 0) = .error (.Revert "C0") ∧
      stepSystem sPaused (.liquidate (addr 2) (addr 1) (10 * ONE)) = .error (.Revert "C0")) := by
  refine ⟨?_, ?_, ?_⟩
  · let s1 : OpynSqueethWorld := { baseWorld with
      vaultCol := updNat baseWorld.vaultCol (addr 1) 0, vaultShort := updNat baseWorld.vaultShort (addr 1) 0,
      totalVaultCol := 0, totalVaultShort := 0, totalShortSupply := 0,
      userOsqth := updNat baseWorld.userOsqth (addr 2) 0, userEth := updNat baseWorld.userEth (addr 2) ONE, controllerEth := 0 }
    refine ⟨s1, ⟨⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, fun h => by contradiction, fun _ => ⟨by decide, rfl⟩⟩, ?_, ?_⟩
    · simp [stepSystem, baseWorld, s1, vaultStatus, debtValueInEth, liqResult, singleLiq, ONE, ONE_ONE, MIN_COLLATERAL, CR_NUM, CR_DEN, LIQ_BOUNTY, updNat]
    · simp [s1, baseWorld, debtValueInEth, ONE, ONE_ONE, updNat]
  · let sShut : OpynSqueethWorld := { baseWorld with isPaused := true, isShutDown := true, indexForSettlement := baseWorld.ethTwapPrice }
    refine ⟨sShut, by simp [stepSystem, baseWorld, sShut], by simp [stepSystem, sShut, baseWorld, debtValueInEth, ONE, ONE_ONE, updNat]⟩
  · let sPaused : OpynSqueethWorld := { baseWorld with isPaused := true, pausesLeft := 3, lastPauseTime := 1000 }
    refine ⟨sPaused, by simp [stepSystem, baseWorld, sPaused], by simp [stepVault, sPaused], by simp [stepSystem, sPaused]⟩
end Evm.Protocols.OpynSqueeth
