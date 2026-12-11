/-
  Evm/Protocols/PythEvm/Global.lean — Formal Verification of Pyth EVM Pull Price Oracle
  Audited Solidity (`pyth/target_chains/ethereum/`):
    `contracts/contracts/pyth/Pyth.sol` (64-79, 95-121, 156-178, 184-194),
    `contracts/contracts/pyth/PythAccumulator.sol` (34-45, 458-500),
    `contracts/contracts/pyth/PythSetters.sol` (14-28),
    `sdk/solidity/AbstractPyth.sol` (43-60, 81-87, 94-113).
  Composes raw subsystems (`stepUpdate` + `stepRead`) via `Evm.Runtime.compose2_inductive_invariant`.
-/
import Evm.Hardforks
import Evm.Runtime.State
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.PythEvm
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-- Global Pyth EVM pull-oracle state (`Pyth.sol`, `PythSetters.sol`, `AbstractPyth.sol`). -/
structure PythWorld where
  price             : Nat  -- `PythStructs.Price.price` (`Pyth.sol:190`)
  conf              : Nat  -- `PythStructs.Price.conf` (`Pyth.sol:191`)
  expo              : Int  -- `PythStructs.Price.expo` (`Pyth.sol:189`, typically `-8`)
  publishTime       : Nat  -- `_state.latestPriceInfo[id].publishTime` (`Pyth.sol:188`, `PythSetters.sol:18`)
  blockTimestamp    : Nat  -- `block.timestamp` (`AbstractPyth.sol:56`)
  maxAge            : Nat  -- Valid staleness window / consumer `age` (`AbstractPyth.sol:23, 52`)
  updateFeeWei      : Nat  -- `_state.singleUpdateFeeInWei` (`Pyth.sol:61, 90`)
  feeEscrowBal      : Nat  -- Contract ETH balance holding collected update fees (`Pyth.sol:77-78`)
  accruedReqFees    : Nat  -- Cumulative minimum required fees across all accepted updates
  wormholeValid     : Bool -- Wormhole VAA & data-source validity (`PythAccumulator.sol:34-45`)
  lastConsumerPrice : Nat  -- Most recent price accepted by a downstream consumer read
  lastConsumerConf  : Nat  -- Most recent confidence width accepted by a downstream consumer read
  deriving DecidableEq, Repr

/-- Unsigned absolute difference `diff(x, y)` (`AbstractPyth.sol:81-87`). -/
def absDiff (x y : Nat) : Nat := if x > y then x - y else y - x

/-- Required update fee `getUpdateFee` (`Pyth.sol:77, 95-121`). -/
def requiredUpdateFee (s : PythWorld) (numUpdates : Nat) : Nat :=
  numUpdates * s.updateFeeWei

/-- Actions for the Pyth pull-update subsystem (`Pyth.sol:64-79, 156-178`). -/
inductive UpdateAction where
  | updatePriceFeeds (newPrice newConf newPublishTime numUpdates msgValue : Nat) (vaaValid : Bool)
  | updatePriceFeedsIfNecessary (newPrice newConf newPublishTime reqPublishTime numUpdates msgValue : Nat)
      (vaaValid : Bool)
  deriving DecidableEq, Repr

/-- Actions for the Pyth read & time-progression subsystem (`Pyth.sol:184-194`, `AbstractPyth.sol:43-60`). -/
inductive ReadAction where
  | getPriceUnsafe
  | getPriceNoOlderThan (age : Nat)
  | getPriceHardened (age maxConfBps : Nat)
  | advanceTime (dt : Nat)
  deriving DecidableEq, Repr

/-- Raw `updatePriceFeeds` & `updatePriceFeedsIfNecessary` subsystem
    (`Pyth.sol:64-79, 156-178`, `PythAccumulator.sol:34-45, 458-500`, `PythSetters.sol:14-28`). -/
def stepUpdate (s : PythWorld) (act : UpdateAction) : RuntimeResult PythWorld :=
  match act with
  | .updatePriceFeeds newPrice newConf newPublishTime numUpdates msgValue vaaValid =>
      if !vaaValid ∨ !s.wormholeValid then .error (.Revert "InvalidWormholeVaa")
      else if msgValue < requiredUpdateFee s numUpdates then .error (.Revert "InsufficientFee")
      else
        let reqFee := requiredUpdateFee s numUpdates
        if newPublishTime > s.publishTime then
          .ok { s with
            price := newPrice, conf := newConf, publishTime := newPublishTime,
            feeEscrowBal := s.feeEscrowBal + msgValue,
            accruedReqFees := s.accruedReqFees + reqFee }
        else
          .ok { s with
            feeEscrowBal := s.feeEscrowBal + msgValue,
            accruedReqFees := s.accruedReqFees + reqFee }
  | .updatePriceFeedsIfNecessary newPrice newConf newPublishTime reqPublishTime numUpdates msgValue vaaValid =>
      if s.publishTime ≥ reqPublishTime then .error (.Revert "NoFreshUpdate")
      else if !vaaValid ∨ !s.wormholeValid then .error (.Revert "InvalidWormholeVaa")
      else if msgValue < requiredUpdateFee s numUpdates then .error (.Revert "InsufficientFee")
      else
        let reqFee := requiredUpdateFee s numUpdates
        if newPublishTime > s.publishTime then
          .ok { s with
            price := newPrice, conf := newConf, publishTime := newPublishTime,
            feeEscrowBal := s.feeEscrowBal + msgValue,
            accruedReqFees := s.accruedReqFees + reqFee }
        else
          .ok { s with
            feeEscrowBal := s.feeEscrowBal + msgValue,
            accruedReqFees := s.accruedReqFees + reqFee }

/-- Raw `getPriceUnsafe`, `getPriceNoOlderThan`, hardened consumer read, and block time subsystem
    (`Pyth.sol:184-194`, `AbstractPyth.sol:43-60, 81-87`). -/
def stepRead (s : PythWorld) (act : ReadAction) : RuntimeResult PythWorld :=
  match act with
  | .getPriceUnsafe =>
      -- `Pyth.sol:184-194`: checks only `publishTime != 0`; ignores staleness AND confidence width!
      if s.publishTime == 0 then .error (.Revert "PriceFeedNotFound")
      else .ok { s with lastConsumerPrice := s.price, lastConsumerConf := s.conf }
  | .getPriceNoOlderThan age =>
      -- `AbstractPyth.sol:50-60`: checks `diff(block.timestamp, publishTime) <= age`; ignores `conf`!
      if s.publishTime == 0 then .error (.Revert "PriceFeedNotFound")
      else if absDiff s.blockTimestamp s.publishTime > age then .error (.Revert "StalePrice")
      else .ok { s with lastConsumerPrice := s.price, lastConsumerConf := s.conf }
  | .getPriceHardened age maxConfBps =>
      if s.publishTime == 0 then .error (.Revert "PriceFeedNotFound")
      else if absDiff s.blockTimestamp s.publishTime > age then .error (.Revert "StalePrice")
      else if s.price == 0 ∨ s.conf * 10000 > s.price * maxConfBps then .error (.Revert "ConfidenceTooWide")
      else .ok { s with lastConsumerPrice := s.price, lastConsumerConf := s.conf }
  | .advanceTime dt =>
      .ok { s with blockTimestamp := s.blockTimestamp + dt }

/-- Global Pyth invariant: initialized feed, non-zero update fee, and fee escrow conservation. -/
def PythGlobalInv (s : PythWorld) : Prop :=
  s.publishTime > 0 ∧
  s.updateFeeWei > 0 ∧
  s.accruedReqFees ≤ s.feeEscrowBal

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {t : RuntimeResult α} {v : α}
    (h : (if c then (Except.error e : RuntimeResult α) else t) = .ok v) :
    ¬ c ∧ t = .ok v := by
  split at h
  · contradiction
  · exact ⟨‹¬ c›, h⟩

/-- Every valid `updatePriceFeeds` overwrites `(price, conf, publishTime)` iff `newPublishTime > oldPublishTime`,
    never decreases `publishTime`, and escrows `msgValue ≥ requiredUpdateFee`. -/
theorem stepUpdate_overwrite_iff_strictly_newer (s s' : PythWorld)
    (newPrice newConf newPublishTime numUpdates msgValue : Nat) (vaaValid : Bool)
    (hStep : stepUpdate s (.updatePriceFeeds newPrice newConf newPublishTime numUpdates msgValue vaaValid) = .ok s') :
    s.publishTime ≤ s'.publishTime ∧
    (newPublishTime > s.publishTime →
      s'.publishTime = newPublishTime ∧ s'.price = newPrice ∧ s'.conf = newConf) ∧
    (newPublishTime ≤ s.publishTime →
      s'.publishTime = s.publishTime ∧ s'.price = s.price ∧ s'.conf = s.conf) ∧
    s'.feeEscrowBal = s.feeEscrowBal + msgValue ∧
    requiredUpdateFee s numUpdates ≤ msgValue := by
  simp only [stepUpdate] at hStep
  rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
  rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩
  have hFeeLe : requiredUpdateFee s numUpdates ≤ msgValue := by omega
  split at hStep
  · rename_i hNew
    injection hStep with hEq; subst hEq; dsimp
    exact ⟨by omega, fun _ => ⟨rfl, rfl, rfl⟩, fun hLe => by omega, rfl, hFeeLe⟩
  · rename_i hOld
    injection hStep with hEq; subst hEq; dsimp
    exact ⟨Nat.le_refl _, fun hGt => by omega, fun _ => ⟨rfl, rfl, rfl⟩, rfl, hFeeLe⟩

/-- `stepUpdate` preserves `PythGlobalInv`, monotonic `publishTime`, and monotonic `feeEscrowBal`. -/
theorem stepUpdate_preserves_inv (s : PythWorld) (act : UpdateAction) (s' : PythWorld)
    (hInv : PythGlobalInv s) (hStep : stepUpdate s act = .ok s') :
    PythGlobalInv s' ∧ s.publishTime ≤ s'.publishTime ∧ s.feeEscrowBal ≤ s'.feeEscrowBal := by
  rcases hInv with ⟨hPub, hFeePos, hEscrow⟩
  cases act with
  | updatePriceFeeds newPrice newConf newPublishTime numUpdates msgValue vaaValid =>
      simp only [stepUpdate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩
      split at hStep <;> (injection hStep with hEq; subst hEq; dsimp [PythGlobalInv]; omega)
  | updatePriceFeedsIfNecessary newPrice newConf newPublishTime reqPublishTime numUpdates msgValue vaaValid =>
      simp only [stepUpdate] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨hFee, hStep⟩
      split at hStep <;> (injection hStep with hEq; subst hEq; dsimp [PythGlobalInv]; omega)

/-- `stepRead` preserves `PythGlobalInv` and leaves `publishTime` and `feeEscrowBal` unchanged. -/
theorem stepRead_preserves_inv (s : PythWorld) (act : ReadAction) (s' : PythWorld)
    (hInv : PythGlobalInv s) (hStep : stepRead s act = .ok s') :
    PythGlobalInv s' ∧ s'.publishTime = s.publishTime ∧ s'.feeEscrowBal = s.feeEscrowBal := by
  rcases hInv with ⟨hPub, hFeePos, hEscrow⟩
  cases act with
  | getPriceUnsafe =>
      simp only [stepRead] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨⟨hPub, hFeePos, hEscrow⟩, rfl, rfl⟩
  | getPriceNoOlderThan age =>
      simp only [stepRead] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨⟨hPub, hFeePos, hEscrow⟩, rfl, rfl⟩
  | getPriceHardened age maxConfBps =>
      simp only [stepRead] at hStep
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      rcases ite_err_eq_ok hStep with ⟨_, hStep⟩
      injection hStep with hEq; subst hEq
      exact ⟨⟨hPub, hFeePos, hEscrow⟩, rfl, rfl⟩
  | advanceTime dt =>
      simp only [stepRead] at hStep
      injection hStep with hEq; subst hEq
      exact ⟨⟨hPub, hFeePos, hEscrow⟩, rfl, rfl⟩

/-- **Theorem 1 (Wrapper-Free Composed Inductive Invariant — Monotonic Publish-Time & Fee Conservation)**:
    For any initial states satisfying `PythGlobalInv` with lower bounds `(minPubTime, minEscrow)`,
    arbitrary interleaving of raw `stepUpdate` and `stepRead` preserves `PythGlobalInv`,
    monotonic `publishTime` (`minPubTime ≤ s.publishTime`), and fee escrow (`minEscrow ≤ s.feeEscrowBal`)
    via `Evm.Runtime.compose2_inductive_invariant`. -/
theorem pyth_monotonic_publish_time_inductive (init : PythWorld → Prop) (minPubTime minEscrow : Nat)
    (hInit : ∀ s, init s → PythGlobalInv s ∧ minPubTime ≤ s.publishTime ∧ minEscrow ≤ s.feeEscrowBal) :
    ∀ s, Reachable (compose2 init stepUpdate stepRead) s →
      PythGlobalInv s ∧ minPubTime ≤ s.publishTime ∧ minEscrow ≤ s.feeEscrowBal :=
  compose2_inductive_invariant init
    (fun s => PythGlobalInv s ∧ minPubTime ≤ s.publishTime ∧ minEscrow ≤ s.feeEscrowBal)
    stepUpdate stepRead hInit
    (fun s a s' ⟨hInv, hPub, hEsc⟩ hStep =>
      let ⟨hInv', hPubMono, hEscMono⟩ := stepUpdate_preserves_inv s a s' hInv hStep
      ⟨hInv', Nat.le_trans hPub hPubMono, Nat.le_trans hEsc hEscMono⟩)
    (fun s a s' ⟨hInv, hPub, hEsc⟩ hStep =>
      let ⟨hInv', hPubEq, hEscEq⟩ := stepRead_preserves_inv s a s' hInv hStep
      ⟨hInv', hPubEq ▸ hPub, hEscEq ▸ hEsc⟩)

/-- Concrete Pyth ETH/USD witness: `$2000` (`expo = -8`), `$1` conf, `maxAge = 60s`, `updateFeeWei = 1`. -/
def witnessPythInit : PythWorld :=
  { price := 200_000_000_000, conf := 100_000_000, expo := -8,
    publishTime := 1000, blockTimestamp := 1000, maxAge := 60,
    updateFeeWei := 1, feeEscrowBal := 1, accruedReqFees := 1, wormholeValid := true,
    lastConsumerPrice := 200_000_000_000, lastConsumerConf := 100_000_000 }

/-- **Theorem 2 (Machine-Checked Real Seam Counterexample — `getPriceUnsafe` Staleness & Wide `conf`)**:
    1. After `advanceTime 3600` (`absDiff 4600 1000 = 3600 > maxAge = 60`), `getPriceUnsafe` (`Pyth.sol:184-194`)
       STILL succeeds and returns the 1-hour-stale price, while `getPriceNoOlderThan` reverts (`StalePrice`).
    2. When a fresh VAA arrives during high volatility with `price = $2000` and `conf = $1200` (`conf > price / 2`),
       `getPriceNoOlderThan` (`AbstractPyth.sol:50-60`) STILL succeeds because it never checks `conf`,
       while a hardened consumer (`getPriceHardened`, 2% max conf) reverts (`ConfidenceTooWide`). -/
theorem counterexample_pyth_unsafe_stale_and_wide_conf_seam :
    ∃ sStale sUnsafe sWideConf sAcceptedWide,
      PythGlobalInv witnessPythInit ∧
      stepRead witnessPythInit (.advanceTime 3600) = .ok sStale ∧
      absDiff sStale.blockTimestamp sStale.publishTime > sStale.maxAge ∧
      stepRead sStale .getPriceUnsafe = .ok sUnsafe ∧
      sUnsafe.lastConsumerPrice = 200_000_000_000 ∧
      stepRead sStale (.getPriceNoOlderThan sStale.maxAge) = .error (.Revert "StalePrice") ∧
      stepUpdate sStale (.updatePriceFeeds 200_000_000_000 120_000_000_000 4600 1 1 true) = .ok sWideConf ∧
      sWideConf.publishTime = 4600 ∧
      sWideConf.conf > sWideConf.price / 2 ∧
      stepRead sWideConf (.getPriceNoOlderThan sWideConf.maxAge) = .ok sAcceptedWide ∧
      sAcceptedWide.lastConsumerConf = 120_000_000_000 ∧
      stepRead sWideConf (.getPriceHardened sWideConf.maxAge 200) = .error (.Revert "ConfidenceTooWide") := by
  refine ⟨
    { witnessPythInit with blockTimestamp := 4600 },
    { witnessPythInit with blockTimestamp := 4600,
                           lastConsumerPrice := 200_000_000_000, lastConsumerConf := 100_000_000 },
    { witnessPythInit with blockTimestamp := 4600, price := 200_000_000_000, conf := 120_000_000_000,
                           publishTime := 4600, feeEscrowBal := 2, accruedReqFees := 2 },
    { witnessPythInit with blockTimestamp := 4600, price := 200_000_000_000, conf := 120_000_000_000,
                           publishTime := 4600, feeEscrowBal := 2, accruedReqFees := 2,
                           lastConsumerPrice := 200_000_000_000, lastConsumerConf := 120_000_000_000 },
    ?_, rfl, by decide, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl⟩
  simp [PythGlobalInv, witnessPythInit]

end Evm.Protocols.PythEvm
