/-
  Evm/Protocols/AaveGho/Global.lean — Formal Model & Verification of Aave GHO
  Verbatim Solidity references (`/home/pgi/trading/audits/evm-next125/gho/src/contracts/`):
    - `gho/GhoToken.sol:34-60`: `mint` (`amount > 0`, `bucketLevel + amount ≤ bucketCapacity`), `burn` (checked `bucketLevel - amount`)
    - `gho/GhoToken.sol:63-114`: `addFacilitator`, `removeFacilitator` (`bucketLevel == 0`), `setFacilitatorBucketCapacity` (NO `newCapacity ≥ bucketLevel` check)
    - `facilitators/flashMinter/GhoFlashMinter.sol:26,68-90,110-117,141-150`: `MAX_FEE = 1e4`, `flashLoan` (mint→callback→pull `amount+fee`→burn `amount`), `updateFee`
    - `facilitators/gsm/Gsm.sol:65-85,124-162,209-249,389-459`: `notFrozen`, `notSeized`, `buyAsset`/`sellAsset`, `setSwapFreeze`, irreversible `seize()`
-/
import Evm.Runtime.State
import Evm.Runtime.Calls
import Evm.Runtime.Composition
namespace Evm.Protocols.AaveGho
open Evm.Vm Evm.Runtime

abbrev AccountId := Nat
def UINT128_MAX : Nat := 2 ^ 128 - 1
def MAX_FEE_BPS : Nat := 10000 -- `GhoFlashMinter.sol:26`
def GSM_ID : AccountId := 1
def FLASH_MINTER_ID : AccountId := 2

def sumFn (xs : List AccountId) (f : AccountId → Nat) : Nat := match xs with | [] => 0 | a :: rest => f a + sumFn rest f
theorem sumFn_congr (xs : List AccountId) (f g : AccountId → Nat) (h : ∀ x ∈ xs, f x = g x) : sumFn xs f = sumFn xs g := by
  induction xs with | nil => rfl | cons a rest ih => simp only [sumFn]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
theorem sumFn_upd_mem (xs : List AccountId) (hnd : xs.Nodup) (f : AccountId → Nat) (t : AccountId) (v : Nat) (hmem : t ∈ xs) :
    sumFn xs (fun x => if x == t then v else f x) + f t = sumFn xs f + v := by
  induction xs with | nil => cases hmem | cons a rest ih =>
    simp only [sumFn]; rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnm, hndR⟩
    by_cases heq : a = t
    · subst heq; rw [sumFn_congr rest (fun x => if x == a then v else f x) f (fun x hx => by have hne : x ≠ a := fun h => hnm (h ▸ hx); simp [hne])]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have hmR : t ∈ rest := by cases hmem with | head => exact absurd rfl heq | tail _ hm => exact hm
      have hih := ih hndR hmR; rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Adversarial Multi-Account Protocol State (`GhoWorld`) & Raw Subsystems -/
structure GhoWorld where
  totalSupply        : Nat
  userBal            : AccountId → Nat
  facilitatorExists  : AccountId → Bool
  bucketCapacity     : AccountId → Nat
  bucketLevel        : AccountId → Nat
  trackedAccounts    : List AccountId
  facilitatorsList   : List AccountId
  flashFeeBps        : Nat
  gsmFrozen          : Bool
  gsmSeized          : Bool
  gsmExposureCap     : Nat
  gsmCurrentExposure : Nat
  gsmAccruedFees     : Nat
  gsmUnderlyingBal   : Nat

def creditBal (s : GhoWorld) (to : AccountId) (amt : Nat) : GhoWorld :=
  { s with userBal := fun x => if x == to then s.userBal x + amt else s.userBal x, trackedAccounts := if to ∈ s.trackedAccounts then s.trackedAccounts else to :: s.trackedAccounts }
def debitBal (s : GhoWorld) (src : AccountId) (amt : Nat) : GhoWorld := { s with userBal := fun x => if x == src then s.userBal x - amt else s.userBal x }
def addBucket (s : GhoWorld) (fac : AccountId) (amt : Nat) : GhoWorld := { s with bucketLevel := fun x => if x == fac then s.bucketLevel x + amt else s.bucketLevel x }
def subBucket (s : GhoWorld) (fac : AccountId) (amt : Nat) : GhoWorld := { s with bucketLevel := fun x => if x == fac then s.bucketLevel x - amt else s.bucketLevel x }

inductive FacilitatorAction where
  | mint (fac recipient : AccountId) (amount : Nat) | burn (fac : AccountId) (amount : Nat)
  | flashLoan (receiver : AccountId) (amount : Nat) (isApprovedBorrower callbackOk : Bool)
  | gsmSellAsset (receiver : AccountId) (assetAmount fee : Nat) | gsmBuyAsset (originator : AccountId) (assetAmount fee : Nat)
  deriving DecidableEq, Repr

inductive AdminAction where
  | addFacilitator (fac : AccountId) (cap : Nat) | removeFacilitator (fac : AccountId)
  | setFacilitatorBucketCapacity (fac : AccountId) (newCap : Nat) | setGsmFreeze (enable : Bool) | seizeGsm | updateFlashFee (newFee : Nat)
  deriving DecidableEq, Repr

def stepFacilitator (s : GhoWorld) (act : FacilitatorAction) : RuntimeResult GhoWorld := match act with
  | .mint fac recipient amount => -- `GhoToken.sol:34-46`
      if amount == 0 then .error (.Revert "INVALID_MINT_AMOUNT") else if s.bucketLevel fac + amount > s.bucketCapacity fac then .error (.Revert "FACILITATOR_BUCKET_CAPACITY_EXCEEDED")
      else let s1 := addBucket (creditBal s recipient amount) fac amount; .ok { s1 with totalSupply := s.totalSupply + amount }
  | .burn fac amount => -- `GhoToken.sol:49-60`
      if amount == 0 then .error (.Revert "INVALID_BURN_AMOUNT") else if amount > s.bucketLevel fac then .error (.Revert "BUCKET_UNDERFLOW")
      else if amount > s.userBal fac then .error (.Revert "INSUFFICIENT_BALANCE") else let s1 := subBucket (debitBal s fac amount) fac amount; .ok { s1 with totalSupply := s.totalSupply - amount }
  | .flashLoan receiver amount isApp cbOk => -- `GhoFlashMinter.sol:68-90,141-143`
      if amount == 0 then .error (.Revert "INVALID_MINT_AMOUNT") else if s.bucketLevel FLASH_MINTER_ID + amount > s.bucketCapacity FLASH_MINTER_ID then .error (.Revert "FACILITATOR_BUCKET_CAPACITY_EXCEEDED")
      else if !cbOk then .error (.Revert "FlashMinter: Callback failed")
      else let fee := if isApp then 0 else (amount * s.flashFeeBps + 5000) / MAX_FEE_BPS
           if fee > s.userBal receiver then .error (.Revert "INSUFFICIENT_REPAYMENT") else .ok (creditBal (debitBal s receiver fee) FLASH_MINTER_ID fee)
  | .gsmSellAsset receiver assetAmount fee => -- `Gsm.sol:157-162,433-459` (1:1 fixed price)
      if s.gsmFrozen then .error (.Revert "GSM_FROZEN") else if s.gsmSeized then .error (.Revert "GSM_SEIZED") else if assetAmount == 0 then .error (.Revert "INVALID_AMOUNT")
      else if fee > assetAmount then .error (.Revert "INVALID_FEE") else if s.gsmCurrentExposure + assetAmount > s.gsmExposureCap then .error (.Revert "EXOGENOUS_ASSET_EXPOSURE_TOO_HIGH")
      else if s.bucketLevel GSM_ID + assetAmount > s.bucketCapacity GSM_ID then .error (.Revert "FACILITATOR_BUCKET_CAPACITY_EXCEEDED")
      else let s1 := addBucket (creditBal (creditBal s receiver (assetAmount - fee)) GSM_ID fee) GSM_ID assetAmount
           .ok { s1 with totalSupply := s.totalSupply + assetAmount, gsmCurrentExposure := s.gsmCurrentExposure + assetAmount, gsmUnderlyingBal := s.gsmUnderlyingBal + assetAmount, gsmAccruedFees := s.gsmAccruedFees + fee }
  | .gsmBuyAsset originator assetAmount fee => -- `Gsm.sol:124-129,389-414` (1:1 fixed price)
      if s.gsmFrozen then .error (.Revert "GSM_FROZEN") else if s.gsmSeized then .error (.Revert "GSM_SEIZED") else if assetAmount == 0 then .error (.Revert "INVALID_AMOUNT")
      else if assetAmount > s.gsmCurrentExposure then .error (.Revert "INSUFFICIENT_AVAILABLE_EXOGENOUS_ASSET_LIQUIDITY") else if assetAmount > s.gsmUnderlyingBal then .error (.Revert "INSUFFICIENT_UNDERLYING")
      else if assetAmount + fee > s.userBal originator then .error (.Revert "INSUFFICIENT_GHO") else if assetAmount > s.bucketLevel GSM_ID then .error (.Revert "BUCKET_UNDERFLOW")
      else let s1 := subBucket (creditBal (debitBal s originator (assetAmount + fee)) GSM_ID fee) GSM_ID assetAmount
           .ok { s1 with totalSupply := s.totalSupply - assetAmount, gsmCurrentExposure := s.gsmCurrentExposure - assetAmount, gsmUnderlyingBal := s.gsmUnderlyingBal - assetAmount, gsmAccruedFees := s.gsmAccruedFees + fee }

def stepAdmin (s : GhoWorld) (act : AdminAction) : RuntimeResult GhoWorld := match act with
  | .addFacilitator fac cap => if s.facilitatorExists fac then .error (.Revert "FACILITATOR_ALREADY_EXISTS") else if cap > UINT128_MAX then .error (.Revert "CAP_OVERFLOW") else .ok { s with facilitatorExists := fun x => if x == fac then true else s.facilitatorExists x, bucketCapacity := fun x => if x == fac then cap else s.bucketCapacity x, facilitatorsList := if fac ∈ s.facilitatorsList then s.facilitatorsList else fac :: s.facilitatorsList } -- `GhoToken.sol:63-82`
  | .removeFacilitator fac => if !s.facilitatorExists fac then .error (.Revert "FACILITATOR_DOES_NOT_EXIST") else if s.bucketLevel fac != 0 then .error (.Revert "FACILITATOR_BUCKET_LEVEL_NOT_ZERO") else .ok { s with facilitatorExists := fun x => if x == fac then false else s.facilitatorExists x, bucketCapacity := fun x => if x == fac then 0 else s.bucketCapacity x } -- `GhoToken.sol:85-101`
  | .setFacilitatorBucketCapacity fac newCap => if !s.facilitatorExists fac then .error (.Revert "FACILITATOR_DOES_NOT_EXIST") else if newCap > UINT128_MAX then .error (.Revert "CAP_OVERFLOW") else .ok { s with bucketCapacity := fun x => if x == fac then newCap else s.bucketCapacity x } -- `GhoToken.sol:104-114`
  | .setGsmFreeze enable => if enable == s.gsmFrozen then .error (.Revert "GSM_FREEZE_NOOP") else .ok { s with gsmFrozen := enable } -- `Gsm.sol:209-217`
  | .seizeGsm => if s.gsmSeized then .error (.Revert "GSM_SEIZED") else .ok { s with gsmSeized := true, gsmCurrentExposure := 0, gsmExposureCap := 0, gsmUnderlyingBal := 0 } -- `Gsm.sol:220-233`
  | .updateFlashFee newFee => if newFee > MAX_FEE_BPS then .error (.Revert "FlashMinter: Fee out of range") else .ok { s with flashFeeBps := newFee } -- `GhoFlashMinter.sol:100-102,145-150`

/-! ### Global Invariant & Inductive Supply / Bucket-Level Conservation -/
def initGho (s : GhoWorld) : Prop :=
  s.totalSupply = 0 ∧ s.trackedAccounts = [] ∧ s.facilitatorsList = [] ∧ (∀ a, s.userBal a = 0) ∧
  (∀ f, s.facilitatorExists f = false ∧ s.bucketCapacity f = 0 ∧ s.bucketLevel f = 0) ∧
  s.gsmCurrentExposure = 0 ∧ s.gsmUnderlyingBal = 0 ∧ s.flashFeeBps ≤ MAX_FEE_BPS

def GlobalInv (s : GhoWorld) : Prop :=
  s.trackedAccounts.Nodup ∧ s.facilitatorsList.Nodup ∧ (∀ a, a ∉ s.trackedAccounts → s.userBal a = 0) ∧
  (∀ f, f ∉ s.facilitatorsList → s.bucketLevel f = 0 ∧ s.bucketCapacity f = 0 ∧ s.facilitatorExists f = false) ∧
  (∀ f, s.facilitatorExists f = false → s.bucketLevel f = 0 ∧ s.bucketCapacity f = 0) ∧
  s.totalSupply = sumFn s.trackedAccounts s.userBal ∧ s.totalSupply = sumFn s.facilitatorsList s.bucketLevel ∧
  s.gsmCurrentExposure ≤ s.gsmUnderlyingBal ∧ s.flashFeeBps ≤ MAX_FEE_BPS ∧ (∀ f, s.bucketCapacity f ≤ UINT128_MAX)

private theorem creditBal_props (s : GhoWorld) (to : AccountId) (amt : Nat) (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.userBal a = 0) :
    (creditBal s to amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (creditBal s to amt).trackedAccounts → (creditBal s to amt).userBal a = 0) ∧
    sumFn (creditBal s to amt).trackedAccounts (creditBal s to amt).userBal = sumFn s.trackedAccounts s.userBal + amt := by
  unfold creditBal; by_cases hmem : to ∈ s.trackedAccounts
  · simp only [hmem, ↓reduceIte]; have hupd := sumFn_upd_mem s.trackedAccounts hnd s.userBal to (s.userBal to + amt) hmem
    refine ⟨hnd, fun a ha => by have hne : a ≠ to := fun h => ha (h ▸ hmem); simp [hne, hsupp a ha], ?_⟩
    rw [sumFn_congr s.trackedAccounts _ (fun x => if x == to then s.userBal to + amt else s.userBal x) (fun x _ => by by_cases h : x = to <;> simp [h])]; omega
  · simp only [hmem, ↓reduceIte]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnd⟩, fun a ha => by have hne : a ≠ to := fun h => ha (h ▸ List.Mem.head _); simp [hne, hsupp a (fun hm => ha (List.Mem.tail _ hm))], ?_⟩
    simp only [sumFn, beq_self_eq_true, ↓reduceIte, hsupp to hmem]; rw [sumFn_congr s.trackedAccounts _ s.userBal (fun x hx => by have hne : x ≠ to := fun h => hmem (h ▸ hx); simp [hne])]; omega

private theorem debitBal_props (s : GhoWorld) (src : AccountId) (amt : Nat) (hnd : s.trackedAccounts.Nodup) (hsupp : ∀ a, a ∉ s.trackedAccounts → s.userBal a = 0) (hle : amt ≤ s.userBal src) :
    (debitBal s src amt).trackedAccounts.Nodup ∧ (∀ a, a ∉ (debitBal s src amt).trackedAccounts → (debitBal s src amt).userBal a = 0) ∧
    sumFn (debitBal s src amt).trackedAccounts (debitBal s src amt).userBal + amt = sumFn s.trackedAccounts s.userBal := by
  unfold debitBal; refine ⟨hnd, fun a ha => by by_cases h : a = src; (subst h; simp [hsupp a ha]); simp [h, hsupp a ha], ?_⟩
  by_cases hmem : src ∈ s.trackedAccounts
  · have hupd := sumFn_upd_mem s.trackedAccounts hnd s.userBal src (s.userBal src - amt) hmem
    dsimp only; rw [sumFn_congr s.trackedAccounts _ (fun x => if x == src then s.userBal src - amt else s.userBal x) (fun x _ => by by_cases h : x = src <;> simp [h])]; omega
  · have h0 := hsupp src hmem; have hamt0 : amt = 0 := by omega
    subst hamt0; dsimp only; rw [sumFn_congr s.trackedAccounts _ s.userBal (fun x _ => by by_cases h : x = src <;> simp [h])]; omega

private theorem bucket_sum (xs : List AccountId) (hnd : xs.Nodup) (f : AccountId → Nat) (fac amt : Nat) (hmem : fac ∈ xs) :
    sumFn xs (fun x => if x == fac then f x + amt else f x) = sumFn xs f + amt ∧ (amt ≤ f fac → sumFn xs (fun x => if x == fac then f x - amt else f x) + amt = sumFn xs f) := by
  constructor
  · have hupd := sumFn_upd_mem xs hnd f fac (f fac + amt) hmem; rw [sumFn_congr xs _ (fun x => if x == fac then f fac + amt else f x) (fun x _ => by by_cases h : x = fac <;> simp [h])]; omega
  · intro hle; have hupd := sumFn_upd_mem xs hnd f fac (f fac - amt) hmem; rw [sumFn_congr xs _ (fun x => if x == fac then f fac - amt else f x) (fun x _ => by by_cases h : x = fac <;> simp [h])]; omega

theorem stepFacilitator_preserves_inv (s : GhoWorld) (act : FacilitatorAction) (s' : GhoWorld) (hInv : GlobalInv s) (hst : stepFacilitator s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hndA, hndF, hsuppA, hsuppF, hnoEx, hsumA, hsumF, hexp, hfee, hcap⟩
  cases act with
  | mint fac recipient amount =>
    unfold stepFacilitator at hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hbc, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; simp at hnz
    have hmemF : fac ∈ s.facilitatorsList := Decidable.byContradiction fun hnm => by have ⟨_, hc0, _⟩ := hsuppF fac hnm; omega
    have hexF : s.facilitatorExists fac = true := Decidable.byContradiction fun h => by simp at h; have ⟨_, hc0⟩ := hnoEx fac h; omega
    rcases creditBal_props s recipient amount hndA hsuppA with ⟨hnd1, hsupp1, hsum1⟩
    have hb1 := (bucket_sum s.facilitatorsList hndF s.bucketLevel fac amount hmemF).1
    exact ⟨hnd1, hndF, hsupp1, fun f hf => by have hne : f ≠ fac := fun h => hf (h ▸ hmemF); simpa [addBucket, creditBal, hne] using hsuppF f hf,
      fun f hf => by dsimp [addBucket, creditBal] at hf; have hne : f ≠ fac := fun h => (by rw [h, hexF] at hf; cases hf); simpa [addBucket, creditBal, hne] using hnoEx f hf,
      by dsimp [addBucket]; omega, by dsimp [addBucket, creditBal]; omega, hexp, hfee, hcap⟩
  | burn fac amount =>
    unfold stepFacilitator at hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst; have ⟨hbl, hst⟩ := ite_err_eq_ok hst; have ⟨hub, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; simp at hnz
    have hmemF : fac ∈ s.facilitatorsList := Decidable.byContradiction fun hnm => by have ⟨hl0, _, _⟩ := hsuppF fac hnm; omega
    have hexF : s.facilitatorExists fac = true := Decidable.byContradiction fun h => by simp at h; have ⟨hl0, _⟩ := hnoEx fac h; omega
    rcases debitBal_props s fac amount hndA hsuppA (by omega) with ⟨hnd1, hsupp1, hsum1⟩
    have hb1 := (bucket_sum s.facilitatorsList hndF s.bucketLevel fac amount hmemF).2 (by omega)
    exact ⟨hnd1, hndF, hsupp1, fun f hf => by have hne : f ≠ fac := fun h => hf (h ▸ hmemF); simpa [subBucket, debitBal, hne] using hsuppF f hf,
      fun f hf => by dsimp [subBucket, debitBal] at hf; have hne : f ≠ fac := fun h => (by rw [h, hexF] at hf; cases hf); simpa [subBucket, debitBal, hne] using hnoEx f hf,
      by dsimp [subBucket]; omega, by dsimp [subBucket, debitBal]; omega, hexp, hfee, hcap⟩
  | flashLoan receiver amount isApp cbOk =>
    unfold stepFacilitator at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst
    dsimp only at hst; have ⟨hrep, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    let fee := if isApp then 0 else (amount * s.flashFeeBps + 5000) / MAX_FEE_BPS
    rcases debitBal_props s receiver fee hndA hsuppA (by omega) with ⟨hnd1, hsupp1, hsum1⟩
    rcases creditBal_props (debitBal s receiver fee) FLASH_MINTER_ID fee hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
    refine ⟨hnd2, hndF, hsupp2, hsuppF, hnoEx, ?_, hsumF, hexp, hfee, hcap⟩
    change s.totalSupply = sumFn (creditBal (debitBal s receiver fee) FLASH_MINTER_ID fee).trackedAccounts (creditBal (debitBal s receiver fee) FLASH_MINTER_ID fee).userBal; omega
  | gsmSellAsset receiver assetAmount fee =>
    unfold stepFacilitator at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst
    have ⟨hfle, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hbc, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; simp at hnz
    have hmemF : GSM_ID ∈ s.facilitatorsList := Decidable.byContradiction fun hnm => by have ⟨_, hc0, _⟩ := hsuppF GSM_ID hnm; omega
    have hexF : s.facilitatorExists GSM_ID = true := Decidable.byContradiction fun h => by simp at h; have ⟨_, hc0⟩ := hnoEx GSM_ID h; omega
    rcases creditBal_props s receiver (assetAmount - fee) hndA hsuppA with ⟨hnd1, hsupp1, hsum1⟩
    rcases creditBal_props (creditBal s receiver (assetAmount - fee)) GSM_ID fee hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
    have hb1 := (bucket_sum s.facilitatorsList hndF s.bucketLevel GSM_ID assetAmount hmemF).1
    exact ⟨hnd2, hndF, hsupp2, fun f hf => by have hne : f ≠ GSM_ID := fun h => hf (h ▸ hmemF); simpa [addBucket, creditBal, hne] using hsuppF f hf,
      fun f hf => by dsimp [addBucket, creditBal] at hf; have hne : f ≠ GSM_ID := fun h => (by rw [h, hexF] at hf; cases hf); simpa [addBucket, creditBal, hne] using hnoEx f hf,
      by dsimp [addBucket]; omega, by dsimp [addBucket, creditBal]; omega, by dsimp; omega, hfee, hcap⟩
  | gsmBuyAsset originator assetAmount fee =>
    unfold stepFacilitator at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hnz, hst⟩ := ite_err_eq_ok hst
    have ⟨hex, hst⟩ := ite_err_eq_ok hst; have ⟨hund, hst⟩ := ite_err_eq_ok hst; have ⟨hgho, hst⟩ := ite_err_eq_ok hst; have ⟨hbl, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; simp at hnz
    have hmemF : GSM_ID ∈ s.facilitatorsList := Decidable.byContradiction fun hnm => by have ⟨hl0, _, _⟩ := hsuppF GSM_ID hnm; omega
    have hexF : s.facilitatorExists GSM_ID = true := Decidable.byContradiction fun h => by simp at h; have ⟨hl0, _⟩ := hnoEx GSM_ID h; omega
    rcases debitBal_props s originator (assetAmount + fee) hndA hsuppA (by omega) with ⟨hnd1, hsupp1, hsum1⟩
    rcases creditBal_props (debitBal s originator (assetAmount + fee)) GSM_ID fee hnd1 hsupp1 with ⟨hnd2, hsupp2, hsum2⟩
    have hb1 := (bucket_sum s.facilitatorsList hndF s.bucketLevel GSM_ID assetAmount hmemF).2 (by omega)
    exact ⟨hnd2, hndF, hsupp2, fun f hf => by have hne : f ≠ GSM_ID := fun h => hf (h ▸ hmemF); simpa [subBucket, creditBal, debitBal, hne] using hsuppF f hf,
      fun f hf => by dsimp [subBucket, creditBal, debitBal] at hf; have hne : f ≠ GSM_ID := fun h => (by rw [h, hexF] at hf; cases hf); simpa [subBucket, creditBal, debitBal, hne] using hnoEx f hf,
      by dsimp [subBucket]; omega, by dsimp [subBucket, creditBal, debitBal]; omega, by dsimp; omega, hfee, hcap⟩

theorem stepAdmin_preserves_inv (s : GhoWorld) (act : AdminAction) (s' : GhoWorld) (hInv : GlobalInv s) (hst : stepAdmin s act = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hndA, hndF, hsuppA, hsuppF, hnoEx, hsumA, hsumF, hexp, hfee, hcap⟩
  cases act with
  | addFacilitator fac cap =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hcle, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    by_cases hmem : fac ∈ s.facilitatorsList
    · simp only [hmem, ↓reduceIte]
      exact ⟨hndA, hndF, hsuppA, fun f hf => by have hne : f ≠ fac := fun h => hf (h ▸ hmem); simpa [hne] using hsuppF f hf,
        fun f hf => by by_cases h : f = fac; (subst h; simp at hf); (simp [h] at hf ⊢; exact hnoEx f hf),
        hsumA, hsumF, hexp, hfee, fun f => by by_cases h : f = fac <;> simp [h, hcap f]; omega⟩
    · simp only [hmem, ↓reduceIte]
      exact ⟨hndA, List.nodup_cons.mpr ⟨hmem, hndF⟩, hsuppA, fun f hf => by have hne : f ≠ fac := fun h => hf (h ▸ List.Mem.head _); simpa [hne] using hsuppF f (fun hm => hf (List.Mem.tail _ hm)),
        fun f hf => by by_cases h : f = fac; (subst h; simp at hf); (simp [h] at hf ⊢; exact hnoEx f hf),
        hsumA, by simp only [sumFn, (hsuppF fac hmem).1, Nat.zero_add]; exact hsumF, hexp, hfee, fun f => by by_cases h : f = fac <;> simp [h, hcap f]; omega⟩
  | removeFacilitator fac =>
    unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; have ⟨hbl0, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; simp at hbl0
    exact ⟨hndA, hndF, hsuppA, fun f hf => by by_cases h : f = fac; (subst h; exact ⟨(hsuppF f hf).1, by simp, by simp⟩); simpa [h] using hsuppF f hf,
      fun f hf => by by_cases h : f = fac; (subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hbl0, trivial⟩); (simp [h] at hf ⊢; exact hnoEx f hf),
      hsumA, hsumF, hexp, hfee, fun f => by by_cases h : f = fac <;> simp [h, hcap f]⟩
  | setFacilitatorBucketCapacity fac newCap =>
    unfold stepAdmin at hst; have ⟨hex, hst⟩ := ite_err_eq_ok hst; have ⟨hcle, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'
    have hmem : fac ∈ s.facilitatorsList := Decidable.byContradiction fun hnm => by have ⟨_, _, hne⟩ := hsuppF fac hnm; simp [hne] at hex
    exact ⟨hndA, hndF, hsuppA, fun f hf => by have hne : f ≠ fac := fun h => hf (h ▸ hmem); simpa [hne] using hsuppF f hf,
      fun f hf => by dsimp at hf; have hne : f ≠ fac := fun h => (by subst h; simp [hf] at hex); simpa [hne] using hnoEx f hf,
      hsumA, hsumF, hexp, hfee, fun f => by by_cases h : f = fac <;> simp [h, hcap f]; omega⟩
  | setGsmFreeze enable => unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hndA, hndF, hsuppA, hsuppF, hnoEx, hsumA, hsumF, hexp, hfee, hcap⟩
  | seizeGsm => unfold stepAdmin at hst; have ⟨_, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hndA, hndF, hsuppA, hsuppF, hnoEx, hsumA, hsumF, by simp, hfee, hcap⟩
  | updateFlashFee newFee => unfold stepAdmin at hst; have ⟨hle, hst⟩ := ite_err_eq_ok hst; injection hst with hs'; subst hs'; exact ⟨hndA, hndF, hsuppA, hsuppF, hnoEx, hsumA, hsumF, hexp, by dsimp; omega, hcap⟩

def ghoSystem : EvmSystem GhoWorld (Action2 FacilitatorAction AdminAction) := compose2 initGho stepFacilitator stepAdmin

/-- **Theorem (a) — GHO Supply & Facilitator Bucket Conservation (`compose2_inductive_invariant`)**. -/
theorem gho_supply_and_bucket_conservation_inductive : ∀ s, Reachable ghoSystem s → GlobalInv s := by
  apply compose2_inductive_invariant initGho GlobalInv stepFacilitator stepAdmin
  · intro s ⟨hts, hacc, hfl, hbal, hfac, hexp, hund, hfee⟩
    exact ⟨by rw [hacc]; exact List.nodup_nil, by rw [hfl]; exact List.nodup_nil, fun a _ => hbal a,
           fun f _ => ⟨(hfac f).2.2, (hfac f).2.1, (hfac f).1⟩, fun f _ => ⟨(hfac f).2.2, (hfac f).2.1⟩,
           by rw [hts, hacc]; rfl, by rw [hts, hfl]; rfl, by omega, hfee, fun f => by rw [(hfac f).2.1]; omega⟩
  · exact stepFacilitator_preserves_inv
  · exact stepAdmin_preserves_inv

def sampleInit : GhoWorld := { totalSupply := 0, userBal := fun _ => 0, facilitatorExists := fun _ => false, bucketCapacity := fun _ => 0, bucketLevel := fun _ => 0, trackedAccounts := [], facilitatorsList := [], flashFeeBps := 0, gsmFrozen := false, gsmSeized := false, gsmExposureCap := 10_000, gsmCurrentExposure := 0, gsmAccruedFees := 0, gsmUnderlyingBal := 0 }
theorem sampleInit_valid : initGho sampleInit := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, by decide⟩

/-- **Theorem (b) — Bucket Capacity Inversion (`GhoToken.sol:104-114`) & Irreversible GSM Seize (`Gsm.sol:220-233`)**. -/
theorem counterexample_gho_bucket_cap_inversion_and_gsm_seize_seam :
    ∃ s1 s2 s3, Reachable ghoSystem s1 ∧ Reachable ghoSystem s2 ∧ Reachable ghoSystem s3 ∧
      s2.bucketLevel GSM_ID = 1000 ∧ s2.bucketCapacity GSM_ID = 200 ∧ s2.bucketCapacity GSM_ID < s2.bucketLevel GSM_ID ∧
      stepFacilitator s2 (.mint GSM_ID 9 1) = .error (.Revert "FACILITATOR_BUCKET_CAPACITY_EXCEEDED") ∧
      s3.gsmSeized = true ∧ s3.gsmUnderlyingBal = 0 ∧ s3.bucketLevel GSM_ID = 1000 ∧ s3.totalSupply = 1000 ∧
      stepFacilitator s3 (.gsmBuyAsset 9 100 0) = .error (.Revert "GSM_SEIZED") := by
  let s0 : GhoWorld := { sampleInit with facilitatorExists := fun x => if x == GSM_ID then true else false, bucketCapacity := fun x => if x == GSM_ID then 10_000 else 0, facilitatorsList := [GSM_ID] }
  have h0 : ghoSystem.step sampleInit (.b (.addFacilitator GSM_ID 10_000)) = .ok s0 := by simp [ghoSystem, compose2, stepAdmin, sampleInit, s0, UINT128_MAX]
  let s1 : GhoWorld := { addBucket (creditBal (creditBal s0 9 1000) GSM_ID 0) GSM_ID 1000 with totalSupply := 1000, gsmCurrentExposure := 1000, gsmUnderlyingBal := 1000, gsmAccruedFees := 0 }
  have h1 : ghoSystem.step s0 (.a (.gsmSellAsset 9 1000 0)) = .ok s1 := by simp [ghoSystem, compose2, stepFacilitator, s0, s1, sampleInit, GSM_ID]
  let s2 : GhoWorld := { s1 with bucketCapacity := fun x => if x == GSM_ID then 200 else s1.bucketCapacity x }
  have h2 : ghoSystem.step s1 (.b (.setFacilitatorBucketCapacity GSM_ID 200)) = .ok s2 := by simp [ghoSystem, compose2, stepAdmin, s1, s2, addBucket, creditBal, s0, UINT128_MAX]
  let s3 : GhoWorld := { s2 with gsmSeized := true, gsmCurrentExposure := 0, gsmExposureCap := 0, gsmUnderlyingBal := 0 }
  have h3 : ghoSystem.step s2 (.b .seizeGsm) = .ok s3 := by simp [ghoSystem, compose2, stepAdmin, s2, s3, s1, addBucket, creditBal, s0, sampleInit]
  have hr1 := Reachable.step (Reachable.step (Reachable.init sampleInit_valid) h0) h1; have hr2 := Reachable.step hr1 h2; have hr3 := Reachable.step hr2 h3
  refine ⟨s1, s2, s3, hr1, hr2, hr3, by simp [s2, s1, addBucket, creditBal, s0, sampleInit], by simp [s2],
    by simp [s2, s1, addBucket, creditBal, s0, sampleInit], by simp [stepFacilitator, s2, s1, addBucket, creditBal, s0, sampleInit],
    rfl, rfl, by simp [s3, s2, s1, addBucket, creditBal, s0, sampleInit], rfl, by simp [stepFacilitator, s3, s2, s1, addBucket, creditBal, s0, sampleInit]⟩
end Evm.Protocols.AaveGho
