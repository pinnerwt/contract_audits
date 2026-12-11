/-
  Solana/Protocols/MarinadeBonds/Shared.lean — On-Chain Structures, Bitmap & Sum Helpers
  Program ID: `vBoNdEvzMrSai7is21XgVYik65mqtaKXuSdMBJ1xkW4` (`lib.rs:38`), `overflow-checks = true` (`Cargo.toml:21`)
-/
import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile

namespace Solana.Protocols.MarinadeBonds

open Solana.Runtime Solana.Protocols.SplToken

/-- `state/config.rs:9-32`: Root configuration account. -/
structure Config where
  adminAuthority                 : Pubkey
  operatorAuthority              : Pubkey
  epochsToClaimSettlement        : Nat
  withdrawLockupEpochs           : Nat
  minimumStakeLamports           : Nat
  bondsWithdrawerAuthority       : Pubkey
  pauseAuthority                 : Pubkey
  paused                         : Bool
  slotsToStartSettlementClaiming : Nat
  deriving DecidableEq, Repr

/-- `state/bond.rs:9-40`: Validator bond PDA `[b"bond_account", config, vote_account]`. -/
structure Bond where
  config      : Pubkey
  voteAccount : Pubkey
  authority   : Pubkey
  deriving DecidableEq, Repr

/-- `state/withdraw_request.rs:9-24`: Withdraw ticket PDA `[b"withdraw_account", bond]`. -/
structure WithdrawRequest where
  voteAccount     : Pubkey
  bond            : Pubkey
  epoch           : Nat
  requestedAmount : Nat
  withdrawnAmount : Nat
  deriving DecidableEq, Repr

/-- `state/settlement.rs:11-43`: Protected-event settlement PDA. -/
structure Settlement where
  bond               : Pubkey
  stakerAuthority    : Pubkey
  merkleRoot         : Nat
  maxTotalClaim      : Nat
  maxMerkleNodes     : Nat
  lamportsFunded     : Nat
  lamportsClaimed    : Nat
  merkleNodesClaimed : Nat
  epochCreatedFor    : Nat
  slotCreatedAt      : Nat
  rentCollector      : Pubkey
  splitRentCollector : Option Pubkey
  splitRentAmount    : Nat
  deriving DecidableEq, Repr

/-- `state/settlement_claims.rs:16-20` & `utils/bitmap.rs:10-44`: Bitmap deduplication PDA. -/
structure SettlementClaims where
  settlement : Pubkey
  maxRecords : Nat
  bitmap     : Nat → Bool

/-- `utils/stake.rs:34-36`: `minimal_size_stake_account = rent_exempt_reserve + minimum_stake_lamports`. -/
def minimalStakeSize (rentReserve : Nat) (cfg : Config) : Nat :=
  rentReserve + cfg.minimumStakeLamports

/-- `utils/bitmap.rs:36-44`: `BitmapProjection::try_to_set`. -/
def bitmapTryToSet (sc : SettlementClaims) (index : Nat) : RuntimeResult (Bool × SettlementClaims) :=
  if index < sc.maxRecords then
    if sc.bitmap index then .ok (false, sc)
    else .ok (true, { sc with bitmap := fun i => if i = index then true else sc.bitmap i })
  else .error (.ProgramError 6057)

/-- Global world state for Marinade Validator Bonds. -/
structure BondsWorld where
  config                  : Config
  bond                    : Bond
  settlementPubkey        : Pubkey
  epoch                   : Nat
  slot                    : Nat
  stakeRentReserve        : Nat
  bondStakeLamports       : Nat
  withdrawReq             : Option WithdrawRequest
  settlement              : Option Settlement
  settlementClaims        : Option SettlementClaims
  settlementStakeLamports : Nat
  merkleLeaf              : Nat → Option (Pubkey × Nat)
  userBalance             : Pubkey → Nat
  bondMintInfo            : Mint

def unclaimedClaimAt (w : BondsWorld) (sc : SettlementClaims) (i : Nat) : Nat :=
  if sc.bitmap i then 0 else match w.merkleLeaf i with | some (_, c) => c | none => 0

def unclaimedNodeAt (w : BondsWorld) (sc : SettlementClaims) (i : Nat) : Nat :=
  if sc.bitmap i then 0 else match w.merkleLeaf i with | some _ => 1 | none => 0

/-- `checks.rs:145-155`: `check_bond_authority`. -/
def isBondAuthority (w : BondsWorld) (signer : Pubkey) : Bool :=
  signer == w.bond.authority || signer == w.bond.voteAccount

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _     => 0
  | n + 1, f => sumRange n f + f n

theorem le_sumRange {n i : Nat} {f : Nat → Nat} (h : i < n) : f i ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold sumRange
    by_cases heq : i = k
    · subst heq; omega
    · have := ih (by omega); omega

theorem sumRange_clear_index {n idx : Nat} {f : Nat → Nat} (h : idx < n) :
    sumRange n (fun i => if i = idx then 0 else f i) + f idx = sumRange n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold sumRange
    by_cases heq : k = idx
    · subst heq
      have hSame : ∀ m, m ≤ k → sumRange m (fun i => if i = k then 0 else f i) = sumRange m f := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          unfold sumRange
          have hne : j ≠ k := by omega
          simp [hne, ihj (by omega)]
      simp only [↓reduceIte, Nat.add_zero, hSame k (Nat.le_refl _)]
    · have hRec := ih (by omega); simp only [heq, ↓reduceIte]; omega

theorem ite_err_ok {α : Type} {c : Bool} {e : RuntimeError} {k : RuntimeResult α} {x : α}
    (h : (if c then .error e else k) = .ok x) : c = false ∧ k = .ok x := by
  cases c <;> simp_all

theorem dite_err_ok {α : Type} {p : Prop} [Decidable p] {e : RuntimeError} {k : RuntimeResult α} {x : α}
    (h : (if p then .error e else k) = .ok x) : ¬p ∧ k = .ok x := by
  by_cases hp : p <;> simp_all

end Solana.Protocols.MarinadeBonds
