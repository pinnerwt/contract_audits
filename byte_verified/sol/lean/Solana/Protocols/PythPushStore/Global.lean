/-
  Solana/Protocols/PythPushStore/Global.lean — First-Principles Verification of
  Pyth Push Oracle (`pyth-push-oracle/src/lib.rs`) & Pyth Price Store
  (`pyth-price-store/src/processor/*.rs`, `accounts/*.rs`, `validate.rs`).
  Instantiates Law I (`NoRiskFreeExtraction`), Law II (`GlobalVaultSolvency`),
  Law III (`VaultLiveness`), inductive invariants, and 2 concrete counterexamples:
    1. `counterexample_prefund_dos_initialize_publisher` (Medium, `initialize_publisher.rs:53-69`)
    2. `counterexample_buffer_update_corrupts_header_on_err` (Low/Lib, `accounts/buffer.rs:153-170`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Ecosystem.FirstPrinciples
namespace Solana.Protocols.PythPushStore
open Solana.Runtime Solana.Ecosystem.FirstPrinciples
/-! ### 1. Constants, Format Magics & Error Codes -/
def PYTH_PUSH_ORACLE_ID     : Pubkey := 101
def PYTH_SOLANA_RECEIVER_ID : Pubkey := 102
def PYTH_PRICE_STORE_ID     : Pubkey := 103
def WORMHOLE_PROGRAM_ID     : Pubkey := 104
def CONFIG_FORMAT           : Nat := 1505352794 -- `accounts/config.rs:8`
def PUBLISHER_CONFIG_FORMAT : Nat := 2258188348 -- `accounts/publisher_config.rs:8`
def BUFFER_FORMAT           : Nat := 2848712303 -- `accounts/buffer.rs:8`
def CONFIG_SIZE             : Nat := 36
def PUBLISHER_CONFIG_SIZE   : Nat := 68
def BUFFER_HEADER_SIZE      : Nat := 48
def BUFFERED_PRICE_SIZE     : Nat := 20         -- `#[repr(C, packed)]` (4+8+8)
def U32_MAX                 : Nat := 4294967295
def ERR_INVALID_ACCOUNT     : RuntimeError := .ProgramError 1
def ERR_MISSING_SIGNATURE   : RuntimeError := .ProgramError 2
def ERR_ILLEGAL_OWNER       : RuntimeError := .ProgramError 3
def ERR_ALREADY_IN_USE      : RuntimeError := .ProgramError 4  -- `SystemError::AccountAlreadyInUse`
def ERR_ALREADY_INITIALIZED : RuntimeError := .ProgramError 5  -- `ReadAccountError::AlreadyInitialized`
def ERR_FORMAT_MISMATCH     : RuntimeError := .ProgramError 6  -- `ReadAccountError::FormatMismatch`
def ERR_DATA_TOO_SHORT      : RuntimeError := .ProgramError 7  -- `ReadAccountError::DataTooShort`
def ERR_NOT_RENT_EXEMPT     : RuntimeError := .ProgramError 8  -- `ProgramError::AccountNotRentExempt`
def ERR_INVALID_LENGTH      : RuntimeError := .ProgramError 9  -- `ExtendError::InvalidLength`
def ERR_NOT_ENOUGH_SPACE    : RuntimeError := .ProgramError 10 -- `ExtendError::NotEnoughSpace`
def ERR_UNSUPPORTED_MSG     : RuntimeError := .ProgramError 11 -- `PushOracleError::UnsupportedMessageType`
def ERR_FEED_MISMATCH       : RuntimeError := .ProgramError 12 -- `PushOracleError::PriceFeedMessageMismatch`
def ERR_INSUFFICIENT_FUNDS  : RuntimeError := .ProgramError 13 -- `ReceiverError::InsufficientFunds`
def ERR_UNVERIFIED_VAA      : RuntimeError := .ProgramError 14 -- `VaaAccount::load` / Merkle / DataSource
def ERR_U32_OVERFLOW        : RuntimeError := .ProgramError 15 -- `checked_add` panic in `buffer::update`
/-! ### 2. Data Structures (1:1 Rust Translation) -/
inductive VerificationLevel where | partialSig (n : Nat) | full
  deriving DecidableEq, Repr, Inhabited
structure PriceFeedState where
  initialized : Bool
  owner : Pubkey
  writeAuthority : Pubkey
  verificationLevel : VerificationLevel
  feedId : Nat
  publishTime : Int
  postedSlot : Nat
  lamports : Nat
  deriving DecidableEq, Repr, Inhabited
structure PushUpdateInput where
  payer : Pubkey
  payerIsSigner : Bool
  shardId : Nat
  feedId : Nat
  treasuryId : Nat
  isPriceFeedMessage : Bool
  msgFeedId : Nat
  msgPublishTime : Int
  vaaOwner : Pubkey
  vaaVerified : Bool
  dataSourceValid : Bool
  merkleProofValid : Bool
  slot : Nat
  deriving DecidableEq, Repr, Inhabited
structure StoreConfig where
  format : Nat
  authority : Pubkey
  lamports : Nat
  deriving DecidableEq, Repr, Inhabited
structure PublisherConfig where
  format : Nat
  publisher : Pubkey
  bufferAccount : Pubkey
  lamports : Nat
  deriving DecidableEq, Repr, Inhabited
structure BufferAccount where
  owner : Pubkey
  lamports : Nat
  dataLen : Nat
  format : Nat
  publisher : Pubkey
  slot : Nat
  numPrices : Nat
  deriving DecidableEq, Repr, Inhabited
structure PythPushStoreState where
  singleUpdateFee : Nat
  treasuryPda : Nat → Pubkey
  treasuryBal : Pubkey → Nat
  treasuryLiab : Pubkey → Nat
  pushPda : Nat → Nat → Pubkey
  priceFeeds : Pubkey → PriceFeedState
  configPda : Pubkey
  storeConfig : StoreConfig
  pubConfigPda : Pubkey → Pubkey
  pubConfigs : Pubkey → PublisherConfig
  buffers : Pubkey → BufferAccount
  wallets : Pubkey → Nat
  rentMin : Nat → Nat
/-! ### 3. Pure Helper & Step Functions (1:1 Verbatim Translation) -/
/-- `pyth-price-store/src/accounts/buffer.rs:142-179` (`buffer::update`). -/
def bufferUpdateRaw (hdr : BufferAccount) (currentSlot newPricesLen : Nat) :
    BufferAccount × RuntimeResult BufferAccount :=
  if newPricesLen % BUFFERED_PRICE_SIZE ≠ 0 then (hdr, .error ERR_INVALID_LENGTH)
  else
    let hdr1 := if hdr.slot ≠ currentSlot then { hdr with slot := currentSlot, numPrices := 0 } else hdr
    let numNew := newPricesLen / BUFFERED_PRICE_SIZE
    if hdr1.numPrices + numNew > U32_MAX then (hdr1, .error ERR_U32_OVERFLOW)
    else
      let endIdx := BUFFERED_PRICE_SIZE * hdr1.numPrices + newPricesLen
      let hdr2 := { hdr1 with numPrices := hdr1.numPrices + numNew }
      if endIdx > hdr.dataLen - BUFFER_HEADER_SIZE then (hdr2, .error ERR_NOT_ENOUGH_SPACE)
      else (hdr2, .ok hdr2)
/-- `pyth-push-oracle/src/lib.rs:41-110` + CPI `pyth-solana-receiver::post_update`. -/
def stepUpdatePriceFeed (s : PythPushStoreState) (inp : PushUpdateInput) : RuntimeResult PythPushStoreState :=
  if !inp.payerIsSigner then .error ERR_MISSING_SIGNATURE
  else if !inp.isPriceFeedMessage then .error ERR_UNSUPPORTED_MSG
  else
    let feedKey := s.pushPda inp.shardId inp.feedId; let curFeed := s.priceFeeds feedKey
    let curTs : Int := if curFeed.initialized then curFeed.publishTime else 0
    if !(inp.msgPublishTime > curTs) then .ok s
    else
      let tKey := s.treasuryPda inp.treasuryId; let tBal := s.treasuryBal tKey
      let feeToPay := if tBal = 0 ∧ s.singleUpdateFee > 0 then max (s.rentMin 0) s.singleUpdateFee else s.singleUpdateFee
      let rentNeeded := if curFeed.initialized then 0 else s.rentMin 134
      let totalCost := feeToPay + rentNeeded
      if s.wallets inp.payer < s.rentMin 0 + totalCost then .error ERR_INSUFFICIENT_FUNDS
      else if inp.vaaOwner ≠ WORMHOLE_PROGRAM_ID ∨ !inp.vaaVerified ∨ !inp.dataSourceValid ∨ !inp.merkleProofValid then .error ERR_UNVERIFIED_VAA
      else if curFeed.initialized ∧ curFeed.writeAuthority ≠ feedKey then .error ERR_INVALID_ACCOUNT
      else if inp.msgFeedId ≠ inp.feedId then .error ERR_FEED_MISMATCH
      else
        let newFeed : PriceFeedState := {
          initialized := true, owner := PYTH_SOLANA_RECEIVER_ID, writeAuthority := feedKey,
          verificationLevel := .full, feedId := inp.msgFeedId, publishTime := inp.msgPublishTime,
          postedSlot := inp.slot, lamports := curFeed.lamports + rentNeeded }
        .ok { s with
          treasuryBal  := fun k => if k = tKey then tBal + feeToPay else s.treasuryBal k
          treasuryLiab := fun k => if k = tKey then s.treasuryLiab k + feeToPay else s.treasuryLiab k
          priceFeeds   := fun k => if k = feedKey then newFeed else s.priceFeeds k
          wallets      := fun k => if k = inp.payer then s.wallets k - totalCost else s.wallets k }
/-- `pyth-price-store/src/processor/initialize.rs:17-46`. -/
def stepStoreInitialize (s : PythPushStoreState) (payer authority : Pubkey) (payerIsSigner : Bool) : RuntimeResult PythPushStoreState :=
  if !payerIsSigner then .error ERR_MISSING_SIGNATURE
  else if s.storeConfig.lamports > 0 then .error ERR_ALREADY_IN_USE
  else if s.storeConfig.format ≠ 0 then .error ERR_ALREADY_INITIALIZED
  else
    let lamports := s.rentMin CONFIG_SIZE
    if s.wallets payer < lamports then .error ERR_INSUFFICIENT_FUNDS
    else .ok { s with
      storeConfig := { format := CONFIG_FORMAT, authority := authority, lamports := lamports }
      wallets     := fun k => if k = payer then s.wallets k - lamports else s.wallets k }
/-- `pyth-price-store/src/processor/initialize_publisher.rs:31-87`. -/
def stepInitializePublisher (s : PythPushStoreState) (authority publisher bufKey : Pubkey) (authorityIsSigner : Bool) : RuntimeResult PythPushStoreState :=
  if !authorityIsSigner then .error ERR_MISSING_SIGNATURE
  else if s.storeConfig.format ≠ CONFIG_FORMAT then .error ERR_FORMAT_MISMATCH
  else if authority ≠ s.storeConfig.authority then .error ERR_MISSING_SIGNATURE
  else
    let pcKey := s.pubConfigPda publisher; let pc := s.pubConfigs pcKey; let buf := s.buffers bufKey
    if pc.lamports > 0 then .error ERR_ALREADY_IN_USE
    else if pc.format ≠ 0 then .error ERR_ALREADY_INITIALIZED
    else if buf.owner ≠ PYTH_PRICE_STORE_ID then .error ERR_ILLEGAL_OWNER
    else if buf.dataLen < BUFFER_HEADER_SIZE then .error ERR_DATA_TOO_SHORT
    else if buf.format ≠ 0 then .error ERR_ALREADY_INITIALIZED
    else if buf.lamports < s.rentMin buf.dataLen then .error ERR_NOT_RENT_EXEMPT
    else
      let pcLamports := s.rentMin PUBLISHER_CONFIG_SIZE
      if s.wallets authority < pcLamports then .error ERR_INSUFFICIENT_FUNDS
      else .ok { s with
        pubConfigs := fun k => if k = pcKey then { format := PUBLISHER_CONFIG_FORMAT, publisher := publisher, bufferAccount := bufKey, lamports := pcLamports } else s.pubConfigs k
        buffers    := fun k => if k = bufKey then { buf with format := BUFFER_FORMAT, publisher := publisher, slot := 0, numPrices := 0 } else s.buffers k
        wallets    := fun k => if k = authority then s.wallets k - pcLamports else s.wallets k }
/-- `pyth-price-store/src/processor/submit_prices.rs:22-57` (on-chain atomic tx). -/
def stepSubmitPrices (s : PythPushStoreState) (publisher bufKey : Pubkey) (pubIsSigner : Bool) (currentSlot newPricesLen : Nat) : RuntimeResult PythPushStoreState :=
  if !pubIsSigner then .error ERR_MISSING_SIGNATURE
  else
    let pc := s.pubConfigs (s.pubConfigPda publisher); let buf := s.buffers bufKey
    if pc.format ≠ PUBLISHER_CONFIG_FORMAT then .error ERR_FORMAT_MISMATCH
    else if pc.publisher ≠ publisher then .error ERR_INVALID_ACCOUNT
    else if pc.bufferAccount ≠ bufKey then .error ERR_INVALID_ACCOUNT
    else if buf.owner ≠ PYTH_PRICE_STORE_ID then .error ERR_ILLEGAL_OWNER
    else if buf.dataLen < BUFFER_HEADER_SIZE then .error ERR_DATA_TOO_SHORT
    else if buf.format ≠ BUFFER_FORMAT then .error ERR_FORMAT_MISMATCH
    else match (bufferUpdateRaw buf currentSlot newPricesLen).2 with
      | .error e   => .error e
      | .ok newBuf => .ok { s with buffers := fun k => if k = bufKey then newBuf else s.buffers k }
/-- Adversarial permissionless SOL transfer to `publisher_config` PDA (`SystemProgram::transfer`). -/
def stepPrefundPubConfigPda (s : PythPushStoreState) (sender targetPublisher : Pubkey) (lamports : Nat) : RuntimeResult PythPushStoreState :=
  if lamports = 0 then .error ERR_INVALID_ACCOUNT
  else if s.wallets sender < lamports then .error ERR_INSUFFICIENT_FUNDS
  else
    let pcKey := s.pubConfigPda targetPublisher; let pc := s.pubConfigs pcKey
    .ok { s with
      pubConfigs := fun k => if k = pcKey then { pc with lamports := pc.lamports + lamports } else s.pubConfigs k
      wallets    := fun k => if k = sender then s.wallets k - lamports else s.wallets k }
/-! ### 4. Unified Transition System & Inductive Invariant -/
inductive PythPushStoreAction where
  | updatePriceFeed (inp : PushUpdateInput)
  | storeInitialize (payer authority : Pubkey) (payerIsSigner : Bool)
  | initializePublisher (authority publisher bufKey : Pubkey) (authorityIsSigner : Bool)
  | submitPrices (publisher bufKey : Pubkey) (pubIsSigner : Bool) (currentSlot newPricesLen : Nat)
  | prefundPubConfigPda (sender targetPublisher : Pubkey) (lamports : Nat)
def stepPythPushStore (s : PythPushStoreState) (a : PythPushStoreAction) : RuntimeResult PythPushStoreState :=
  match a with
  | .updatePriceFeed inp => stepUpdatePriceFeed s inp
  | .storeInitialize p auth sig => stepStoreInitialize s p auth sig
  | .initializePublisher auth pub buf sig => stepInitializePublisher s auth pub buf sig
  | .submitPrices pub buf sig slot len => stepSubmitPrices s pub buf sig slot len
  | .prefundPubConfigPda sender target lam => stepPrefundPubConfigPda s sender target lam
def PythPushStoreInv (s : PythPushStoreState) : Prop :=
  (∀ k, s.treasuryBal k ≥ s.treasuryLiab k) ∧
  (∀ shard feed, (s.priceFeeds (s.pushPda shard feed)).initialized = true →
      (s.priceFeeds (s.pushPda shard feed)).verificationLevel = .full ∧
      (s.priceFeeds (s.pushPda shard feed)).writeAuthority = s.pushPda shard feed ∧
      (s.priceFeeds (s.pushPda shard feed)).feedId = feed ∧
      (s.priceFeeds (s.pushPda shard feed)).lamports ≥ s.rentMin 134) ∧
  (s.storeConfig.format = CONFIG_FORMAT → s.storeConfig.lamports ≥ s.rentMin CONFIG_SIZE) ∧
  (∀ pub, (s.pubConfigs (s.pubConfigPda pub)).format = PUBLISHER_CONFIG_FORMAT →
      (s.pubConfigs (s.pubConfigPda pub)).publisher = pub ∧
      (s.pubConfigs (s.pubConfigPda pub)).lamports ≥ s.rentMin PUBLISHER_CONFIG_SIZE ∧
      (s.buffers (s.pubConfigs (s.pubConfigPda pub)).bufferAccount).format = BUFFER_FORMAT ∧
      (s.buffers (s.pubConfigs (s.pubConfigPda pub)).bufferAccount).publisher = pub) ∧
  (∀ bk, (s.buffers bk).format = BUFFER_FORMAT →
      (s.buffers bk).dataLen ≥ BUFFER_HEADER_SIZE ∧
      (s.buffers bk).numPrices * BUFFERED_PRICE_SIZE ≤ (s.buffers bk).dataLen - BUFFER_HEADER_SIZE ∧
      (s.buffers bk).lamports ≥ s.rentMin (s.buffers bk).dataLen) ∧
  (∀ s1 f1 s2 f2, s.pushPda s1 f1 = s.pushPda s2 f2 → s1 = s2 ∧ f1 = f2) ∧
  (∀ p1 p2, s.pubConfigPda p1 = s.pubConfigPda p2 → p1 = p2)
theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {e : RuntimeError}
    {t : RuntimeResult α} {v : α} (h : (if c then .error e else t) = .ok v) : ¬ c ∧ t = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩
theorem bufferUpdateRaw_ok_spec {hdr newBuf : BufferAccount} {slot len : Nat}
    (hOk : (bufferUpdateRaw hdr slot len).2 = .ok newBuf) :
    newBuf.format = hdr.format ∧ newBuf.publisher = hdr.publisher ∧
    newBuf.dataLen = hdr.dataLen ∧ newBuf.lamports = hdr.lamports ∧
    newBuf.numPrices * BUFFERED_PRICE_SIZE ≤ hdr.dataLen - BUFFER_HEADER_SIZE := by
  unfold bufferUpdateRaw at hOk; split at hOk; · simp at hOk
  rename_i hMod
  have hMod0 : len % BUFFERED_PRICE_SIZE = 0 := by omega
  have hDivMul : (len / BUFFERED_PRICE_SIZE) * BUFFERED_PRICE_SIZE = len := by
    have := Nat.div_add_mod len BUFFERED_PRICE_SIZE; rw [hMod0, Nat.add_zero] at this; rw [Nat.mul_comm]; omega
  dsimp only at hOk
  by_cases hSlot : hdr.slot ≠ slot
  · simp [hSlot] at hOk; split at hOk; · simp at hOk
    split at hOk; · simp at hOk
    rename_i hSp; simp only [Except.ok.injEq] at hOk; subst hOk
    exact ⟨rfl, rfl, rfl, rfl, by rw [hDivMul]; omega⟩
  · simp [hSlot] at hOk; split at hOk; · simp at hOk
    split at hOk; · simp at hOk
    rename_i hSp; simp only [Except.ok.injEq] at hOk; subst hOk
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩; rw [Nat.add_mul, hDivMul, Nat.mul_comm hdr.numPrices BUFFERED_PRICE_SIZE]; omega
/-! ### 5. Inductive Preservation Proofs -/
theorem stepUpdatePriceFeed_preserves {s s' : PythPushStoreState} {inp : PushUpdateInput}
    (hInv : PythPushStoreInv s) (hOk : stepUpdatePriceFeed s inp = .ok s') :
    PythPushStoreInv s' ∧ (∀ u, s'.wallets u ≤ s.wallets u) ∧
    (s' = s ∨ let k := s.pushPda inp.shardId inp.feedId
      (s'.priceFeeds k).initialized = true ∧ (s'.priceFeeds k).verificationLevel = .full ∧
      (s'.priceFeeds k).feedId = inp.feedId ∧
      ((s.priceFeeds k).initialized = true → (s'.priceFeeds k).publishTime > (s.priceFeeds k).publishTime)) := by
  rcases hInv with ⟨hTr, hFeed, hCfg, hPub, hBuf, hPushInj, hPcInj⟩
  unfold stepUpdatePriceFeed at hOk
  obtain ⟨_, h1⟩ := ite_err_eq_ok hOk; obtain ⟨_, h2⟩ := ite_err_eq_ok h1
  by_cases hStale : !(inp.msgPublishTime > (if (s.priceFeeds (s.pushPda inp.shardId inp.feedId)).initialized
                                             then (s.priceFeeds (s.pushPda inp.shardId inp.feedId)).publishTime else 0))
  · simp only [hStale, ↓reduceIte, Except.ok.injEq] at h2; subst h2
    exact ⟨⟨hTr, hFeed, hCfg, hPub, hBuf, hPushInj, hPcInj⟩, fun _ => Nat.le_refl _, Or.inl rfl⟩
  · simp only [hStale] at h2
    obtain ⟨_, h3⟩ := ite_err_eq_ok h2; obtain ⟨_, h4⟩ := ite_err_eq_ok h3
    obtain ⟨_, h5⟩ := ite_err_eq_ok h4; obtain ⟨hFeedEq, h6⟩ := ite_err_eq_ok h5
    simp only [Except.ok.injEq] at h6
    have hFid : inp.msgFeedId = inp.feedId := by
      cases Decidable.em (inp.msgFeedId = inp.feedId) with | inl h => exact h | inr h => exact absurd h hFeedEq
    subst h6
    refine ⟨⟨?_, ?_, hCfg, hPub, hBuf, hPushInj, hPcInj⟩, ?_, Or.inr ⟨by simp, by simp, by simp [hFid], ?_⟩⟩
    · intro k; by_cases hk : k = s.treasuryPda inp.treasuryId
      · subst hk; simp only [↓reduceIte]; have := hTr (s.treasuryPda inp.treasuryId); omega
      · simp only [hk, ↓reduceIte]; exact hTr k
    · intro sh fd hInit; by_cases hk : s.pushPda sh fd = s.pushPda inp.shardId inp.feedId
      · obtain ⟨rfl, rfl⟩ := hPushInj _ _ _ _ hk
        refine ⟨by simp, by simp, by simp [hFid], ?_⟩; simp only [↓reduceIte]
        by_cases hOld : (s.priceFeeds (s.pushPda inp.shardId inp.feedId)).initialized = true
        · simp only [hOld, ↓reduceIte]; have := (hFeed inp.shardId inp.feedId hOld).2.2.2; omega
        · simp [hOld]
      · simp only [hk, ↓reduceIte] at hInit ⊢; exact hFeed sh fd hInit
    · intro u; by_cases hu : u = inp.payer
      · subst hu; simp only [↓reduceIte]; exact Nat.sub_le _ _
      · simp only [hu, ↓reduceIte]; exact Nat.le_refl _
    · intro hWasInit; simp only [↓reduceIte]
      simp only [hWasInit, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hStale; omega
theorem stepInitializePublisher_preserves {s s' : PythPushStoreState} {authority publisher bufKey : Pubkey} {sig : Bool}
    (hInv : PythPushStoreInv s) (hOk : stepInitializePublisher s authority publisher bufKey sig = .ok s') :
    PythPushStoreInv s' ∧ (∀ u, s'.wallets u ≤ s.wallets u) := by
  rcases hInv with ⟨hTr, hFeed, hCfg, hPub, hBuf, hPushInj, hPcInj⟩
  unfold stepInitializePublisher at hOk
  obtain ⟨_, h1⟩ := ite_err_eq_ok hOk; obtain ⟨_, h2⟩ := ite_err_eq_ok h1; obtain ⟨_, h3⟩ := ite_err_eq_ok h2
  obtain ⟨_, h4⟩ := ite_err_eq_ok h3; obtain ⟨_, h5⟩ := ite_err_eq_ok h4; obtain ⟨_, h6⟩ := ite_err_eq_ok h5
  obtain ⟨hLen, h7⟩ := ite_err_eq_ok h6; obtain ⟨hFmt0, h8⟩ := ite_err_eq_ok h7
  obtain ⟨hRent, h9⟩ := ite_err_eq_ok h8; obtain ⟨_, h10⟩ := ite_err_eq_ok h9
  simp only [Except.ok.injEq] at h10; subst h10
  have hBufFmtZero : (s.buffers bufKey).format = 0 := by omega
  refine ⟨⟨hTr, hFeed, hCfg, ?_, ?_, hPushInj, hPcInj⟩, fun u => ?_⟩
  · intro pub hPcFmt; by_cases hp : s.pubConfigPda pub = s.pubConfigPda publisher
    · have hEq := hPcInj pub publisher hp; subst hEq; exact ⟨by simp, by simp, by simp, by simp⟩
    · simp only [hp, ↓reduceIte] at hPcFmt ⊢; obtain ⟨h1', h2', h3', h4'⟩ := hPub pub hPcFmt
      have hNeBuf : (s.pubConfigs (s.pubConfigPda pub)).bufferAccount ≠ bufKey := by
        intro hEq; rw [hEq, hBufFmtZero] at h3'; simp [BUFFER_FORMAT] at h3'
      simp only [hNeBuf, ↓reduceIte]; exact ⟨h1', h2', h3', h4'⟩
  · intro bk hBFmt; by_cases hbk : bk = bufKey
    · subst hbk; simp only [↓reduceIte]; exact ⟨by omega, by simp, by omega⟩
    · simp only [hbk, ↓reduceIte] at hBFmt ⊢; exact hBuf bk hBFmt
  · by_cases hu : u = authority
    · subst hu; simp only [↓reduceIte]; exact Nat.sub_le _ _
    · simp only [hu, ↓reduceIte]; exact Nat.le_refl _
theorem stepSubmitPrices_preserves {s s' : PythPushStoreState} {publisher bufKey : Pubkey} {sig : Bool} {slot len : Nat}
    (hInv : PythPushStoreInv s) (hOk : stepSubmitPrices s publisher bufKey sig slot len = .ok s') :
    PythPushStoreInv s' ∧ s'.wallets = s.wallets := by
  rcases hInv with ⟨hTr, hFeed, hCfg, hPub, hBuf, hPushInj, hPcInj⟩
  unfold stepSubmitPrices at hOk
  obtain ⟨_, h1⟩ := ite_err_eq_ok hOk; obtain ⟨_, h2⟩ := ite_err_eq_ok h1; obtain ⟨_, h3⟩ := ite_err_eq_ok h2
  obtain ⟨_, h4⟩ := ite_err_eq_ok h3; obtain ⟨_, h5⟩ := ite_err_eq_ok h4; obtain ⟨_, h6⟩ := ite_err_eq_ok h5
  obtain ⟨hFmt, h7⟩ := ite_err_eq_ok h6; have hBufFmt : (s.buffers bufKey).format = BUFFER_FORMAT := by omega
  cases hRes : (bufferUpdateRaw (s.buffers bufKey) slot len).2 with
  | error e => rw [hRes] at h7; simp at h7
  | ok newBuf =>
      rw [hRes] at h7; simp only [Except.ok.injEq] at h7; subst h7
      obtain ⟨hNFmt, hNPub, hNLen, hNLam, hNBound⟩ := bufferUpdateRaw_ok_spec hRes
      have hOldBuf := hBuf bufKey hBufFmt
      refine ⟨⟨hTr, hFeed, hCfg, ?_, ?_, hPushInj, hPcInj⟩, rfl⟩
      · intro pub hPcFmt; obtain ⟨h1', h2', h3', h4'⟩ := hPub pub hPcFmt
        by_cases hEq : (s.pubConfigs (s.pubConfigPda pub)).bufferAccount = bufKey
        · rw [hEq]; simp only [↓reduceIte]; rw [hEq] at h4'; exact ⟨h1', h2', hNFmt.trans hBufFmt, hNPub.trans h4'⟩
        · simp only [hEq, ↓reduceIte]; exact ⟨h1', h2', h3', h4'⟩
      · intro bk hBFmt; by_cases hbk : bk = bufKey
        · subst hbk; simp only [↓reduceIte]; rw [hNLen, hNLam]; exact ⟨hOldBuf.1, hNBound, hOldBuf.2.2⟩
        · simp only [hbk, ↓reduceIte] at hBFmt ⊢; exact hBuf bk hBFmt
theorem stepPythPushStore_preserves {s s' : PythPushStoreState} {a : PythPushStoreAction}
    (hInv : PythPushStoreInv s) (hOk : stepPythPushStore s a = .ok s') :
    PythPushStoreInv s' ∧ (∀ u, s'.wallets u ≤ s.wallets u) := by
  cases a with
  | updatePriceFeed inp => have h := stepUpdatePriceFeed_preserves hInv hOk; exact ⟨h.1, h.2.1⟩
  | storeInitialize p auth sig =>
      rcases hInv with ⟨hTr, hFeed, hCfg, hPub, hBuf, hPushInj, hPcInj⟩
      unfold stepPythPushStore stepStoreInitialize at hOk
      obtain ⟨_, h1⟩ := ite_err_eq_ok hOk; obtain ⟨_, h2⟩ := ite_err_eq_ok h1
      obtain ⟨_, h3⟩ := ite_err_eq_ok h2; obtain ⟨_, h4⟩ := ite_err_eq_ok h3
      simp only [Except.ok.injEq] at h4; subst h4
      refine ⟨⟨hTr, hFeed, fun _ => Nat.le_refl _, hPub, hBuf, hPushInj, hPcInj⟩, fun u => ?_⟩
      by_cases hu : u = p
      · subst hu; simp only [↓reduceIte]; exact Nat.sub_le _ _
      · simp only [hu, ↓reduceIte]; exact Nat.le_refl _
  | initializePublisher auth pub buf sig => exact stepInitializePublisher_preserves hInv hOk
  | submitPrices pub buf sig slot len =>
      have h := stepSubmitPrices_preserves hInv hOk; exact ⟨h.1, fun u => by rw [h.2]; exact Nat.le_refl _⟩
  | prefundPubConfigPda sender target lam =>
      rcases hInv with ⟨hTr, hFeed, hCfg, hPub, hBuf, hPushInj, hPcInj⟩
      unfold stepPythPushStore stepPrefundPubConfigPda at hOk
      obtain ⟨_, h1⟩ := ite_err_eq_ok hOk; obtain ⟨_, h2⟩ := ite_err_eq_ok h1
      simp only [Except.ok.injEq] at h2; subst h2
      refine ⟨⟨hTr, hFeed, hCfg, ?_, hBuf, hPushInj, hPcInj⟩, fun u => ?_⟩
      · intro pub hPcFmt; by_cases hp : s.pubConfigPda pub = s.pubConfigPda target
        · have hEq := hPcInj pub target hp; subst hEq; simp only [↓reduceIte] at hPcFmt ⊢
          obtain ⟨h1', h2', h3', h4'⟩ := hPub pub hPcFmt; exact ⟨h1', by omega, h3', h4'⟩
        · simp only [hp, ↓reduceIte] at hPcFmt ⊢; exact hPub pub hPcFmt
      · by_cases hu : u = sender
        · subst hu; simp only [↓reduceIte]; exact Nat.sub_le _ _
        · simp only [hu, ↓reduceIte]; exact Nat.le_refl _
/-! ### 6. Instantiation of All 3 Universal First-Principles Laws -/
def pythPushStoreEco (init : PythPushStoreState → Prop) : DeFiEcosystem PythPushStoreState PythPushStoreAction where
  sys := { init := init, step := stepPythPushStore }
  isPermissionless := fun a => match a with
    | .updatePriceFeed _ | .submitPrices _ _ _ _ _ | .prefundPubConfigPda _ _ _ => True
    | _ => False
  netValue := fun u s => s.wallets u
  vaultBal := fun s v => s.treasuryBal v
  vaultLiabilities := fun s v => s.treasuryLiab v
  maturedClaim := fun u _ s =>
    let pc := s.pubConfigs (s.pubConfigPda u); let buf := s.buffers pc.bufferAccount
    if pc.format = PUBLISHER_CONFIG_FORMAT ∧ buf.owner = PYTH_PRICE_STORE_ID ∧
       buf.dataLen ≥ BUFFER_HEADER_SIZE + BUFFERED_PRICE_SIZE then 1 else 0
  receivedValue := fun u s s' =>
    if (s'.buffers (s.pubConfigs (s.pubConfigPda u)).bufferAccount).numPrices ≥ 1 then 1 else 0
theorem pythPushStore_noRiskFreeExtraction (init : PythPushStoreState → Prop)
    (hInit : ∀ s, init s → PythPushStoreInv s) (attacker : Pubkey) :
    NoRiskFreeExtraction (pythPushStoreEco init) attacker :=
  noRiskFreeExtraction_of_step (pythPushStoreEco init) PythPushStoreInv attacker
    (inductive_invariant _ PythPushStoreInv hInit (fun _ _ _ hi hst => (stepPythPushStore_preserves hi hst).1))
    (fun _ _ _ hi hst => (stepPythPushStore_preserves hi hst).1)
    (fun _ _ _ hi _ hst => (stepPythPushStore_preserves hi hst).2 attacker)
theorem pythPushStore_globalVaultSolvency (init : PythPushStoreState → Prop)
    (hInit : ∀ s, init s → PythPushStoreInv s) : GlobalVaultSolvency (pythPushStoreEco init) :=
  globalVaultSolvency_of_inv (pythPushStoreEco init) PythPushStoreInv hInit
    (fun _ _ _ hi hst => (stepPythPushStore_preserves hi hst).1) (fun _ v hi => hi.1 v)
theorem pythPushStore_vaultLiveness (init : PythPushStoreState → Prop)
    (hInit : ∀ s, init s → PythPushStoreInv s) : VaultLiveness (pythPushStoreEco init) (fun _ => True) := by
  apply vaultLiveness_of_inv (pythPushStoreEco init) PythPushStoreInv (fun _ => True) hInit
    (fun _ _ _ hi hst => (stepPythPushStore_preserves hi hst).1)
  intro s u _ hi _ hPos; dsimp [pythPushStoreEco] at hPos ⊢
  by_cases hCond : (s.pubConfigs (s.pubConfigPda u)).format = PUBLISHER_CONFIG_FORMAT ∧
                   (s.buffers (s.pubConfigs (s.pubConfigPda u)).bufferAccount).owner = PYTH_PRICE_STORE_ID ∧
                   (s.buffers (s.pubConfigs (s.pubConfigPda u)).bufferAccount).dataLen ≥ BUFFER_HEADER_SIZE + BUFFERED_PRICE_SIZE
  · rcases hCond with ⟨hPcFmt, hOwn, hCap⟩
    obtain ⟨hPubEq, _, hBufFmt, _⟩ := hi.2.2.2.1 u hPcFmt
    let bk := (s.pubConfigs (s.pubConfigPda u)).bufferAccount
    let nextSlot := (s.buffers bk).slot + 1
    refine ⟨.submitPrices u bk true nextSlot BUFFERED_PRICE_SIZE,
            { s with buffers := fun k => if k = bk then { s.buffers bk with slot := nextSlot, numPrices := 1 } else s.buffers k },
            trivial, ?_, ?_⟩
    · simp only [stepPythPushStore, stepSubmitPrices, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ne_eq, hPcFmt, not_true_eq_false, hPubEq, hOwn, hBufFmt, bk]
      have hGeHdr : ¬ (s.buffers (s.pubConfigs (s.pubConfigPda u)).bufferAccount).dataLen < BUFFER_HEADER_SIZE := by omega
      simp only [hGeHdr, ↓reduceIte]; unfold bufferUpdateRaw
      have hLt20 : ¬ ((s.buffers (s.pubConfigs (s.pubConfigPda u)).bufferAccount).dataLen - BUFFER_HEADER_SIZE < 20) := by
        simp only [BUFFERED_PRICE_SIZE] at hCap; omega
      simp [BUFFERED_PRICE_SIZE, U32_MAX, hLt20, hOwn, hBufFmt, bk, nextSlot]
    · simp only [hPcFmt, hOwn, hCap, and_self, ↓reduceIte, bk]; simp
  · simp only [hCond, ↓reduceIte] at hPos; omega
/-! ### 7. Concrete Vulnerability Counterexamples -/
/-- Counterexample 1 (Medium — Permanent PDA Init DoS, `initialize_publisher.rs:53-69`). -/
theorem counterexample_prefund_dos_initialize_publisher
    (s : PythPushStoreState) (attacker authority publisher bufKey : Pubkey)
    (hAuth : s.storeConfig.format = CONFIG_FORMAT ∧ s.storeConfig.authority = authority)
    (hAtkBal : s.wallets attacker ≥ 1) :
    ∃ s1, stepPrefundPubConfigPda s attacker publisher 1 = .ok s1 ∧
          stepInitializePublisher s1 authority publisher bufKey true = .error ERR_ALREADY_IN_USE := by
  refine ⟨{ s with
    pubConfigs := fun k => if k = s.pubConfigPda publisher
      then { s.pubConfigs (s.pubConfigPda publisher) with lamports := (s.pubConfigs (s.pubConfigPda publisher)).lamports + 1 } else s.pubConfigs k
    wallets := fun k => if k = attacker then s.wallets k - 1 else s.wallets k }, ?_, ?_⟩
  · unfold stepPrefundPubConfigPda; have hLt : ¬ s.wallets attacker < 1 := by omega
    simp [hLt]
  · unfold stepInitializePublisher; have hPos : (s.pubConfigs (s.pubConfigPda publisher)).lamports + 1 > 0 := by omega
    simp [hAuth.1, hAuth.2, hPos]
/-- Counterexample 2 (Low/Lib — Header Corruption on Error, `accounts/buffer.rs:153-170`). -/
theorem counterexample_buffer_update_corrupts_header_on_err :
    let hdr : BufferAccount :=
      ⟨PYTH_PRICE_STORE_ID, 1000000, BUFFER_HEADER_SIZE + BUFFERED_PRICE_SIZE, BUFFER_FORMAT, 1, 10, 1⟩
    let res := bufferUpdateRaw hdr 10 BUFFERED_PRICE_SIZE
    res.2 = .error ERR_NOT_ENOUGH_SPACE ∧ res.1.numPrices * BUFFERED_PRICE_SIZE > res.1.dataLen - BUFFER_HEADER_SIZE :=
  ⟨rfl, by decide⟩
end Solana.Protocols.PythPushStore
