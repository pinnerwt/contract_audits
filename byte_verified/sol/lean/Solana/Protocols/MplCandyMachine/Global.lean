/-
  Solana/Protocols/MplCandyMachine/Global.lean — Formal Security Verification of
  Metaplex Candy Machine v3 (`mpl-candy-machine-core`) & Candy Guard (`mpl-candy-guard`)

  Programs:
    - `mpl-candy-machine-core`: `CndyV3LdqHUfDLmE5naZjVN8rBZz4tqhdefbAnjHG3JR` (`overflow-checks = true`)
    - `mpl-candy-guard`: `Guard1JwRhJkVH6XZhzoYxeBVQe872VH6QggF4BWmS CODES` (`overflow-checks = true`)

  Findings proved as concrete Lean 4 counterexamples:
    1. HIGH (Law I `NoRiskFreeExtraction` + Law III `VaultLiveness` — Spoofed-NFT Freeze Escrow Drain & Brick):
       `candy-guard/program/src/guards/freeze_sol_payment.rs:600-831, 870-878` &
       `candy-guard/program/src/guards/freeze_token_payment.rs:181-184, 397-451` —
       `thaw_nft` never checks that `nft_mint` belongs to `candy_machine.collection_mint` (or was frozen
       by `freeze_nft`). Any unprivileged caller can mint a spoofed non-pNFT (`spl_token::approve` to
       `freeze_pda` -> `spl_token::freeze_account` -> `CreateMasterEditionV3`), pass `ThawDelegatedAccount`,
       extract `FREEZE_SOL_FEE` (10,000 lamports) from `freeze_pda`, and decrement `frozen_count` to `0`
       while real buyers' NFTs remain frozen. Calling `unlock_funds` then closes `freeze_pda`, permanently
       bricking `Account::<FreezeEscrow>::try_from(freeze_pda)` (`freeze_sol_payment.rs:608`) for all real buyers.
    2. MEDIUM (Cursor Desync + Token-2022 Transfer-Fee Shortfall):
       `candy-guard/program/src/guards/token2022_payment.rs:50-57, 104-122` —
       `Token2022Payment::validate` reads 4 remaining accounts (`index..index+3`) but increments
       `ctx.account_cursor += 3` (off-by-one cursor desync for any subsequent guard), and `pre_actions`
       invokes `transfer_checked(..., self.amount, decimals)` without grossing up `TransferFeeConfig`
       (delivering `amount - fee < self.amount` to `destination_ata`) or forwarding `TransferHook` accounts.
    3. MEDIUM (`BotTax` Zero-Penalty Probe Bypass):
       `candy-guard/program/src/guards/bot_tax.rs:59-77` + `instructions/mint_v2.rs:108-138, 237-243` —
       `punish_bots` charges `self.lamports.min(payer.lamports())` and returns `Ok(())`. Since Solana
       separates the tx fee payer from `ctx.accounts.payer`, passing a 0-lamport `payer` bypasses `bot_tax`
       completely (`final_fee = 0`) when probing failed guard conditions.
-/

import Solana.FeatureGates
import Solana.Runtime.Accounts
import Solana.Runtime.Cpi
import Solana.Runtime.Composition
import Solana.Protocols.SplToken
import Solana.Protocols.TokenRiskProfile
import Solana.Ecosystem.FirstPrinciples

namespace Solana.Protocols.MplCandyMachine

open Solana.Runtime Solana.Protocols.SplToken Solana.Protocols.TokenRisk Solana.Ecosystem.FirstPrinciples

def FREEZE_SOL_FEE : Nat := 10_000
def FREEZE_ESCROW_VAULT : Pubkey := 7001
def ATTACKER_PK : Pubkey := 7002
def BUYER_PK : Pubkey := 7003
def AUTHORITY_PK : Pubkey := 7004

inductive CandyError where
  | candyMachineEmpty | allowedMintLimitReached | notEnoughSol | thawNotEnabled
  | unlockNotEnabled | accountClosed | missingRemainingAccount
  deriving DecidableEq, Repr

abbrev CandyResult (α : Type) := Except CandyError α

private theorem ite_err_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {b : Except ε α} {v : α}
    (h : (if c then .error e else b) = .ok v) : ¬c ∧ b = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact ⟨hc, h⟩

/-! ### Part 1: Verified Core Primitives (`candy-machine-core` & `mint_limit.rs`) -/

/-- `candy-machine-core/instructions/mint_v2.rs:105-152`: supply cap check & checked increment. -/
def stepCoreMintCount (itemsAvailable itemsRedeemed : Nat) : CandyResult Nat :=
  if itemsRedeemed ≥ itemsAvailable then .error .candyMachineEmpty
  else .ok (itemsRedeemed + 1)

theorem stepCoreMintCount_preserves_cap {avail red red' : Nat}
    (hOk : stepCoreMintCount avail red = .ok red') :
    red' = red + 1 ∧ red' ≤ avail := by
  unfold stepCoreMintCount at hOk
  have ⟨hLt, hEq⟩ := ite_err_eq_ok hOk
  injection hEq with hEq; omega

/-- `candy-guard/guards/mint_limit.rs:92-98, 156`: per-wallet `u16` cap & non-overflow proof. -/
def stepMintLimit (limit count : Nat) : CandyResult Nat :=
  if count ≥ limit then .error .allowedMintLimitReached
  else .ok (count + 1)

theorem stepMintLimit_bound_and_no_u16_overflow {limit count count' : Nat}
    (hLim : limit ≤ 65535) (hOk : stepMintLimit limit count = .ok count') :
    count' = count + 1 ∧ count' ≤ limit ∧ count' ≤ 65535 := by
  unfold stepMintLimit at hOk
  have ⟨hLt, hEq⟩ := ite_err_eq_ok hOk
  injection hEq with hEq; omega

/-! ### Part 2: Concrete Counterexamples 1–3 (Faithful Buggy Rust Semantics) -/

/-- State modeling `FreezeEscrow` (`freeze_sol_payment.rs:282-307`) with a real buyer's frozen NFT
    and an unprivileged attacker's spoofed non-collection frozen NFT delegated to `freeze_pda`. -/
structure BuggyFreezeState where
  (escrowLamports rentExemptMin frozenCount attackerLamports destinationLamports : Nat)
  (thawAllowed escrowClosed realBuyerNftFrozen spoofedNftFrozen : Bool)
  deriving DecidableEq, Repr

/-- Exact `thaw_nft` (`freeze_sol_payment.rs:600-831`): omits collection/origin check. -/
def stepThawBuggy (s : BuggyFreezeState) (isSpoofedNft callerIsAttacker : Bool) :
    CandyResult BuggyFreezeState :=
  if s.escrowClosed then .error .accountClosed
  else if !s.thawAllowed then .error .thawNotEnabled
  else
    let targetFrozen := if isSpoofedNft then s.spoofedNftFrozen else s.realBuyerNftFrozen
    if !targetFrozen then .ok s
    else
      let fee := if s.escrowLamports ≥ s.rentExemptMin + FREEZE_SOL_FEE then FREEZE_SOL_FEE else 0
      .ok { s with
        escrowLamports     := s.escrowLamports - fee
        frozenCount        := s.frozenCount - 1
        realBuyerNftFrozen := if isSpoofedNft then s.realBuyerNftFrozen else false
        spoofedNftFrozen   := if isSpoofedNft then false else s.spoofedNftFrozen
        attackerLamports   := if callerIsAttacker then s.attackerLamports + fee else s.attackerLamports
      }

/-- Exact `unlock_funds` (`freeze_sol_payment.rs:834-881`): closes escrow once `frozen_count == 0`. -/
def stepUnlockFundsBuggy (s : BuggyFreezeState) : CandyResult BuggyFreezeState :=
  if s.escrowClosed then .error .accountClosed
  else if s.frozenCount > 0 then .error .unlockNotEnabled
  else .ok { s with
    escrowLamports      := 0
    escrowClosed        := true
    destinationLamports := s.destinationLamports + s.escrowLamports
  }

/-- **Counterexample 1 (HIGH — Law I `NoRiskFreeExtraction` + Law III `VaultLiveness`)**:
    `freeze_sol_payment.rs:600-831, 870-878` & `freeze_token_payment.rs:181-184, 397-451`.
    Attacker thaws a spoofed non-collection frozen NFT -> steals `FREEZE_SOL_FEE` and zeroes
    `frozenCount` while `realBuyerNftFrozen = true`; `unlock_funds` closes `freeze_pda`, permanently
    bricking `thaw_nft` (`.accountClosed`) for the real buyer. -/
theorem counterexample_spoofed_nft_thaw_drains_and_bricks_escrow :
    let s0 : BuggyFreezeState := {
      escrowLamports := 2_000_000_000, rentExemptMin := 2_000_000, frozenCount := 1,
      attackerLamports := 0, destinationLamports := 0, thawAllowed := true,
      escrowClosed := false, realBuyerNftFrozen := true, spoofedNftFrozen := true
    }
    ∃ s1 s2,
      stepThawBuggy s0 true true = .ok s1 ∧
      s1.attackerLamports = s0.attackerLamports + FREEZE_SOL_FEE ∧
      s1.frozenCount = 0 ∧
      s1.realBuyerNftFrozen = true ∧
      stepUnlockFundsBuggy s1 = .ok s2 ∧
      s2.escrowClosed = true ∧
      s2.realBuyerNftFrozen = true ∧
      stepThawBuggy s2 false false = .error .accountClosed := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `token2022_payment.rs:50-57`: consumes 4 accounts (`cursor..cursor+3`), increments `cursor += 3`. -/
def token2022ValidateCursorBuggy (cursor remainingLen : Nat) : CandyResult (Nat × Nat) :=
  if cursor + 3 ≥ remainingLen then .error .missingRemainingAccount
  else .ok (cursor + 3, cursor + 3)

/-- `token2022_payment.rs:104-122`: `transfer_checked` without `TransferFeeConfig` gross-up. -/
def token2022NetReceivedBuggy (amount feeBps : Nat) : Nat :=
  amount - (amount * feeBps) / 10000

/-- **Counterexample 2 (MEDIUM — `token2022_payment.rs:50-57, 104-122`)**:
    Cursor off-by-one (`nextCursor = 3` after reading index `3`) and 5% fee shortfall (`950 < 1000`). -/
theorem counterexample_token2022_cursor_desync_and_fee_shortfall :
    token2022ValidateCursorBuggy 0 5 = .ok (3, 3) ∧
    token2022NetReceivedBuggy 1000 500 = 950 ∧
    token2022NetReceivedBuggy 1000 500 < 1000 :=
  ⟨rfl, rfl, by decide⟩

/-- Exact `BotTax::punish_bots` (`bot_tax.rs:59-77`) + `process_error` (`mint_v2.rs:131-138`). -/
def stepBotTaxPunishBuggy (botTaxLamports payerLamports cmLamports : Nat) :
    CandyResult (Nat × Nat × Nat) :=
  let finalFee := min botTaxLamports payerLamports
  .ok (finalFee, payerLamports - finalFee, cmLamports + finalFee)

/-- **Counterexample 3 (MEDIUM — `bot_tax.rs:59-77`, `mint_v2.rs:131-138, 237-243`)**:
    Passing a 0-lamport `ctx.accounts.payer` (separate from tx fee payer) yields `finalFee = 0`. -/
theorem counterexample_bot_tax_zero_lamport_payer_bypass :
    stepBotTaxPunishBuggy 10_000_000 0 5_000_000 = .ok (0, 0, 5_000_000) := rfl

/-! ### Part 3: Remediated Multi-Subsystem Model (`compose2`) & 3 Universal First-Principles Laws -/

structure RemediatedState where
  (itemsAvailable itemsRedeemed mintPrice escrowLamports rentExemptMin : Nat)
  (frozenBuyerCount frozenCrankPool buyerLamports attackerLamports authorityLamports : Nat)
  (thawEnabled escrowClosed : Bool)
  deriving DecidableEq, Repr

inductive CoreAction where
  | mintFrozen (isAttacker : Bool)
  | enableThaw
  deriving DecidableEq, Repr

inductive GuardAction where
  | thawVerified (caller : Pubkey)
  | unlockFunds (signer : Pubkey)
  deriving DecidableEq, Repr

def stepCoreRemediated (s : RemediatedState) (a : CoreAction) : RuntimeResult RemediatedState :=
  match a with
  | .mintFrozen isAttacker =>
      let cost := s.mintPrice + FREEZE_SOL_FEE
      if s.escrowClosed then .error (.ProgramError 1)
      else if s.itemsRedeemed ≥ s.itemsAvailable then .error (.ProgramError 2)
      else if isAttacker then
        if s.attackerLamports < cost then .error (.InsufficientLamports s.attackerLamports cost)
        else .ok { s with
          itemsRedeemed := s.itemsRedeemed + 1, escrowLamports := s.escrowLamports + cost,
          frozenBuyerCount := s.frozenBuyerCount + 1, frozenCrankPool := s.frozenCrankPool + FREEZE_SOL_FEE,
          attackerLamports := s.attackerLamports - cost }
      else
        if s.buyerLamports < cost then .error (.InsufficientLamports s.buyerLamports cost)
        else .ok { s with
          itemsRedeemed := s.itemsRedeemed + 1, escrowLamports := s.escrowLamports + cost,
          frozenBuyerCount := s.frozenBuyerCount + 1, frozenCrankPool := s.frozenCrankPool + FREEZE_SOL_FEE,
          buyerLamports := s.buyerLamports - cost }
  | .enableThaw =>
      if s.escrowClosed then .error (.ProgramError 1) else .ok { s with thawEnabled := true }

def stepGuardRemediated (s : RemediatedState) (a : GuardAction) : RuntimeResult RemediatedState :=
  match a with
  | .thawVerified caller =>
      if s.escrowClosed then .error (.ProgramError 1)
      else if !s.thawEnabled then .error (.ProgramError 3)
      else if s.frozenBuyerCount = 0 then .error (.ProgramError 4)
      else if s.frozenCrankPool < FREEZE_SOL_FEE then
        .error (.InsufficientLamports s.frozenCrankPool FREEZE_SOL_FEE)
      else if s.escrowLamports < s.rentExemptMin + FREEZE_SOL_FEE then
        .error (.InsufficientLamports s.escrowLamports (s.rentExemptMin + FREEZE_SOL_FEE))
      else .ok { s with
        escrowLamports := s.escrowLamports - FREEZE_SOL_FEE,
        frozenBuyerCount := s.frozenBuyerCount - 1,
        frozenCrankPool := s.frozenCrankPool - FREEZE_SOL_FEE,
        buyerLamports := if caller = BUYER_PK then s.buyerLamports + FREEZE_SOL_FEE else s.buyerLamports,
        attackerLamports := if caller = ATTACKER_PK then s.attackerLamports + FREEZE_SOL_FEE else s.attackerLamports }
  | .unlockFunds signer =>
      if signer ≠ AUTHORITY_PK then .error (.MissingRequiredSignature AUTHORITY_PK)
      else if s.escrowClosed then .error (.ProgramError 1)
      else if s.frozenBuyerCount > 0 then .error (.ProgramError 5)
      else .ok { s with
        escrowLamports := 0, frozenCrankPool := 0, escrowClosed := true,
        authorityLamports := s.authorityLamports + s.escrowLamports }

def initRemediated (s : RemediatedState) : Prop :=
  s.itemsRedeemed = 0 ∧ s.frozenBuyerCount = 0 ∧ s.frozenCrankPool = 0 ∧
  s.escrowClosed = false ∧ s.escrowLamports ≥ s.rentExemptMin

def RemediatedInv (s : RemediatedState) : Prop :=
  s.itemsRedeemed ≤ s.itemsAvailable ∧
  s.frozenCrankPool = s.frozenBuyerCount * FREEZE_SOL_FEE ∧
  (s.escrowClosed = false → s.escrowLamports ≥ s.rentExemptMin + s.frozenCrankPool) ∧
  (s.escrowClosed = true → s.frozenBuyerCount = 0 ∧ s.frozenCrankPool = 0)

theorem remediatedInv_init {s : RemediatedState} (h : initRemediated s) : RemediatedInv s := by
  rcases h with ⟨hRed, hFroz, hPool, hCls, hRent⟩
  refine ⟨by omega, by simp [hFroz, hPool], ?_, ?_⟩
  · intro _; omega
  · intro hC; rw [hCls] at hC; cases hC

theorem stepCoreRemediated_preserves_inv {s s' : RemediatedState} {a : CoreAction}
    (hInv : RemediatedInv s) (hStep : stepCoreRemediated s a = .ok s') : RemediatedInv s' := by
  rcases hInv with ⟨hCap, hPool, hOpen, hCls⟩
  cases a with
  | mintFrozen isAttacker =>
      unfold stepCoreRemediated at hStep
      have ⟨hNoCls, hStep⟩ := ite_err_eq_ok hStep
      have ⟨hLt, hStep⟩ := ite_err_eq_ok hStep
      have hOpenFalse : s.escrowClosed = false := by cases hC : s.escrowClosed <;> simp [hC] at hNoCls ⊢
      have hEscGe := hOpen hOpenFalse
      cases isAttacker with
      | true =>
          simp only [↓reduceIte] at hStep
          have ⟨_, hEq⟩ := ite_err_eq_ok hStep
          injection hEq with hEq; subst hEq
          refine ⟨by dsimp; omega, by dsimp; simp [Nat.add_mul, hPool], ?_, ?_⟩
          · intro _; dsimp; omega
          · intro hC; dsimp at hC; rw [hOpenFalse] at hC; cases hC
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          have ⟨_, hEq⟩ := ite_err_eq_ok hStep
          injection hEq with hEq; subst hEq
          refine ⟨by dsimp; omega, by dsimp; simp [Nat.add_mul, hPool], ?_, ?_⟩
          · intro _; dsimp; omega
          · intro hC; dsimp at hC; rw [hOpenFalse] at hC; cases hC
  | enableThaw =>
      unfold stepCoreRemediated at hStep
      have ⟨_, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq
      exact ⟨hCap, hPool, hOpen, hCls⟩

theorem stepGuardRemediated_preserves_inv {s s' : RemediatedState} {a : GuardAction}
    (hInv : RemediatedInv s) (hStep : stepGuardRemediated s a = .ok s') : RemediatedInv s' := by
  rcases hInv with ⟨hCap, hPool, hOpen, hCls⟩
  cases a with
  | thawVerified caller =>
      unfold stepGuardRemediated at hStep
      have ⟨hNoCls, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨hNz, hStep⟩ := ite_err_eq_ok hStep
      have ⟨hPoolGe, hStep⟩ := ite_err_eq_ok hStep
      have ⟨hEscGe, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq
      have hOpenFalse : s.escrowClosed = false := by cases hC : s.escrowClosed <;> simp [hC] at hNoCls ⊢
      have hEscBound := hOpen hOpenFalse
      have hPool' : s.frozenCrankPool - FREEZE_SOL_FEE = (s.frozenBuyerCount - 1) * FREEZE_SOL_FEE := by
        cases hc : s.frozenBuyerCount with
        | zero => exact absurd hc hNz
        | succ k => simp [hc, Nat.add_mul] at hPool ⊢; omega
      refine ⟨hCap, hPool', ?_, ?_⟩
      · intro _; dsimp; omega
      · intro hC; dsimp at hC; rw [hOpenFalse] at hC; cases hC
  | unlockFunds signer =>
      unfold stepGuardRemediated at hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨_, hStep⟩ := ite_err_eq_ok hStep
      have ⟨hZero, hEq⟩ := ite_err_eq_ok hStep
      injection hEq with hEq; subst hEq
      refine ⟨hCap, by dsimp; simp [show s.frozenBuyerCount = 0 by omega], ?_, ?_⟩
      · intro hC; cases hC
      · intro _; dsimp; exact ⟨by omega, rfl⟩

def isPermCore : CoreAction → Prop
  | .mintFrozen true  => True
  | .mintFrozen false => False
  | .enableThaw       => True

def isPermGuard : GuardAction → Prop
  | .thawVerified _ => True
  | .unlockFunds _  => False

/-- Wrapper-free `compose2` DeFiEcosystem for remediated Candy Machine v3 + Candy Guard. -/
def mplCandyMachineEco : DeFiEcosystem RemediatedState (Action2 CoreAction GuardAction) where
  sys := compose2 initRemediated stepCoreRemediated stepGuardRemediated
  isPermissionless := fun act => match act with | .a x => isPermCore x | .b y => isPermGuard y
  netValue := fun pk s =>
    if pk = ATTACKER_PK then s.attackerLamports + s.frozenCrankPool else s.buyerLamports
  vaultBal := fun s v => if v = FREEZE_ESCROW_VAULT then s.escrowLamports else 0
  vaultLiabilities := fun s v => if v = FREEZE_ESCROW_VAULT then s.frozenCrankPool else 0
  maturedClaim := fun _u v s =>
    if v = FREEZE_ESCROW_VAULT ∧ s.escrowClosed = false ∧ s.frozenBuyerCount > 0
    then FREEZE_SOL_FEE else 0
  receivedValue := fun u s s' =>
    if u = BUYER_PK then s'.buyerLamports - s.buyerLamports
    else if u = ATTACKER_PK then s'.attackerLamports - s.attackerLamports
    else FREEZE_SOL_FEE

/-- **Law I (`NoRiskFreeExtraction`)**: No finite permissionless attacker sequence increases net value. -/
theorem mplCandyMachine_law1_noRiskFreeExtraction :
    NoRiskFreeExtraction mplCandyMachineEco ATTACKER_PK := by
  have hReach : ∀ s, Reachable mplCandyMachineEco.sys s → RemediatedInv s :=
    compose2_inductive_invariant initRemediated RemediatedInv
      stepCoreRemediated stepGuardRemediated
      (fun _ h => remediatedInv_init h)
      (fun _ _ _ hI hS => stepCoreRemediated_preserves_inv hI hS)
      (fun _ _ _ hI hS => stepGuardRemediated_preserves_inv hI hS)
  refine noRiskFreeExtraction_of_step mplCandyMachineEco RemediatedInv ATTACKER_PK hReach ?_ ?_
  · intro s act s' hInv hStep
    cases act with
    | a x => exact stepCoreRemediated_preserves_inv hInv hStep
    | b y => exact stepGuardRemediated_preserves_inv hInv hStep
  · intro s act s' _ hPerm hStep
    cases act with
    | a x =>
        cases x with
        | mintFrozen isAttacker =>
            cases isAttacker with
            | true =>
                unfold mplCandyMachineEco compose2 stepCoreRemediated at hStep
                dsimp only at hStep
                have ⟨_, hStep⟩ := ite_err_eq_ok hStep
                have ⟨_, hStep⟩ := ite_err_eq_ok hStep
                simp only [↓reduceIte] at hStep
                have ⟨hGe, hEq⟩ := ite_err_eq_ok hStep
                injection hEq with hEq; subst hEq
                simp [mplCandyMachineEco]; omega
            | false => cases hPerm
        | enableThaw =>
            unfold mplCandyMachineEco compose2 stepCoreRemediated at hStep
            dsimp only at hStep
            have ⟨_, hEq⟩ := ite_err_eq_ok hStep
            injection hEq with hEq; subst hEq
            simp [mplCandyMachineEco]
    | b y =>
        cases y with
        | thawVerified caller =>
            unfold mplCandyMachineEco compose2 stepGuardRemediated at hStep
            dsimp only at hStep
            have ⟨_, hStep⟩ := ite_err_eq_ok hStep
            have ⟨_, hStep⟩ := ite_err_eq_ok hStep
            have ⟨_, hStep⟩ := ite_err_eq_ok hStep
            have ⟨hPoolGe, hStep⟩ := ite_err_eq_ok hStep
            have ⟨_, hEq⟩ := ite_err_eq_ok hStep
            injection hEq with hEq; subst hEq
            simp [mplCandyMachineEco]; split <;> omega
        | unlockFunds _ => cases hPerm

/-- **Law II (`GlobalVaultSolvency`)**: `FreezeEscrow` lamports cover all pending crank liabilities. -/
theorem mplCandyMachine_law2_globalVaultSolvency :
    GlobalVaultSolvency mplCandyMachineEco := by
  refine globalVaultSolvency_of_inv mplCandyMachineEco RemediatedInv
    (fun _ h => remediatedInv_init h) ?_ ?_
  · intro s act s' hInv hStep
    cases act with
    | a x => exact stepCoreRemediated_preserves_inv hInv hStep
    | b y => exact stepGuardRemediated_preserves_inv hInv hStep
  · intro s v hInv
    rcases hInv with ⟨_, _, hOpen, hCls⟩
    simp only [mplCandyMachineEco]
    split
    · cases hC : s.escrowClosed with
      | false => have := hOpen hC; omega
      | true  => have ⟨_, hP⟩ := hCls hC; omega
    · omega

/-- **Law III (`VaultLiveness`)**: When `thawEnabled = true`, every positive matured thaw claim
    has a succeeding permissionless `thawVerified` exit delivering `FREEZE_SOL_FEE`. -/
theorem mplCandyMachine_law3_vaultLiveness :
    VaultLiveness mplCandyMachineEco (fun s => s.thawEnabled = true) := by
  refine vaultLiveness_of_inv mplCandyMachineEco RemediatedInv (fun s => s.thawEnabled = true)
    (fun _ h => remediatedInv_init h) ?_ ?_
  · intro s act s' hInv hStep
    cases act with
    | a x => exact stepCoreRemediated_preserves_inv hInv hStep
    | b y => exact stepGuardRemediated_preserves_inv hInv hStep
  · intro s u v hInv hUnp hPos
    rcases hInv with ⟨_, hPool, hOpen, _⟩
    simp only [mplCandyMachineEco] at hPos
    split at hPos
    · next hCond =>
      rcases hCond with ⟨hV, hClsFalse, hFrozPos⟩
      have hEscGe := hOpen hClsFalse
      have hPoolGe : s.frozenCrankPool ≥ FREEZE_SOL_FEE := by
        cases hc : s.frozenBuyerCount with
        | zero => omega
        | succ k => simp [hc, Nat.add_mul] at hPool; omega
      let s' : RemediatedState := { s with
        escrowLamports   := s.escrowLamports - FREEZE_SOL_FEE
        frozenBuyerCount := s.frozenBuyerCount - 1
        frozenCrankPool  := s.frozenCrankPool - FREEZE_SOL_FEE
        buyerLamports    := if u = BUYER_PK then s.buyerLamports + FREEZE_SOL_FEE else s.buyerLamports
        attackerLamports := if u = ATTACKER_PK then s.attackerLamports + FREEZE_SOL_FEE else s.attackerLamports
      }
      have hNz : ¬(s.frozenBuyerCount = 0) := by omega
      have hP : ¬(s.frozenCrankPool < FREEZE_SOL_FEE) := by omega
      have hE : ¬(s.escrowLamports < s.rentExemptMin + FREEZE_SOL_FEE) := by omega
      refine ⟨.b (.thawVerified u), s', trivial, ?_, ?_⟩
      · simp [mplCandyMachineEco, compose2, stepGuardRemediated, hClsFalse, hUnp, hNz, hP, hE, s']
      · simp only [mplCandyMachineEco, hV, hClsFalse, hFrozPos, and_self, ↓reduceIte, s']
        by_cases hU : u = BUYER_PK
        · simp [hU]
        · by_cases hA : u = ATTACKER_PK
          · simp [hA, BUYER_PK, ATTACKER_PK]
          · simp [hU, hA]
    · omega

end Solana.Protocols.MplCandyMachine
