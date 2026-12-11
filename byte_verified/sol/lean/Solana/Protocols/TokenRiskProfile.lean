/-
  Solana/Protocols/TokenRiskProfile.lean — On-Chain Token Risk Classification Layer

  Classifies every Solana SPL Token / Token-2022 `Mint` by its concrete on-chain
  extension & authority state so that ANY DeFi protocol audit immediately knows
  which tokens and pools are AT RISK for:
    - `Tier0_Safe`: Legacy `Tokenkeg` or extension-free Token-2022 (exact delivery, 0 hook, 0 delegate)
    - `Tier1_FeeOnTransfer`: Token-2022 `TransferFeeConfig` active (shortfall on naive credit)
    - `Tier2_FreezeOrNonTransferable`: `NonTransferable` or active `freezeAuthority` (liquidation/withdraw DoS)
    - `Tier3_TransferHook`: Token-2022 `TransferHook` active (CPI reentrancy during transfer!)
    - `Tier4_PermanentDelegate`: Token-2022 `PermanentDelegate` active (bypasses vault PDA owner;
      enables self-transfer drain in protocols missing `input_account != input_vault`, e.g., RWA xStocks!)
-/

import Solana.Protocols.SplToken

namespace Solana.Protocols.TokenRisk

open Solana.Runtime
open Solana.Protocols.SplToken

/-- Ordered risk tiers for Solana SPL Token / Token-2022 mints. -/
inductive RiskTier where
  | tier0Safe
  | tier1FeeOnTransfer
  | tier2FreezeOrNonTransferable
  | tier3TransferHook
  | tier4PermanentDelegate
  deriving DecidableEq, Repr, Inhabited

/-- Structured risk profile derived directly from a `Mint`'s on-chain state. -/
structure TokenRiskProfile where
  programKind          : TokenProgramKind
  hasTransferFee       : Bool
  hasTransferHook      : Bool
  hasPermanentDelegate : Bool
  isNonTransferable    : Bool
  hasFreezeAuthority   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Compute the exact `TokenRiskProfile` of any SPL Token / Token-2022 `Mint`. -/
def classifyMint (m : Mint) : TokenRiskProfile :=
  match m.programKind with
  | .splToken => {
      programKind          := .splToken
      hasTransferFee       := false
      hasTransferHook      := false
      hasPermanentDelegate := false
      isNonTransferable    := false
      hasFreezeAuthority   := m.freezeAuthority.isSome
    }
  | .token2022 => {
      programKind          := .token2022
      hasTransferFee       := m.extensions.transferFee.isSome
      hasTransferHook      := m.extensions.transferHook.isSome
      hasPermanentDelegate := m.extensions.permanentDelegate.isSome
      isNonTransferable    := m.extensions.nonTransferable
      hasFreezeAuthority   := m.freezeAuthority.isSome
    }

/-- Highest risk tier triggered by a `TokenRiskProfile`. -/
def RiskTier.ofProfile (p : TokenRiskProfile) : RiskTier :=
  if p.hasPermanentDelegate then .tier4PermanentDelegate
  else if p.hasTransferHook then .tier3TransferHook
  else if p.isNonTransferable || p.hasFreezeAuthority then .tier2FreezeOrNonTransferable
  else if p.hasTransferFee then .tier1FeeOnTransfer
  else .tier0Safe

/-- True iff a pool pairing `(mint0, mint1)` is exposed to a `PermanentDelegate` mint
    (meaning either side's permanent delegate can bypass vault PDA ownership!). -/
def poolExposedToPermanentDelegate (m0 m1 : Mint) : Bool :=
  (classifyMint m0).hasPermanentDelegate || (classifyMint m1).hasPermanentDelegate

/-- True iff a pool pairing `(mint0, mint1)` can trigger CPI reentrancy via `TransferHook`. -/
def poolExposedToTransferHook (m0 m1 : Mint) : Bool :=
  (classifyMint m0).hasTransferHook || (classifyMint m1).hasTransferHook

/-- **Theorem**: If `(classifyMint m).hasTransferFee = false ∧ hasTransferHook = false ∧
    hasPermanentDelegate = false ∧ isNonTransferable = false`, then `SplToken.isSafeMint m` holds! -/
theorem cleanProfile_implies_isSafeMint (m : Mint)
    (hFee  : (classifyMint m).hasTransferFee = false)
    (hHook : (classifyMint m).hasTransferHook = false)
    (hPD   : (classifyMint m).hasPermanentDelegate = false)
    (hNT   : (classifyMint m).isNonTransferable = false) :
    isSafeMint m := by
  unfold classifyMint at hFee hHook hPD hNT
  cases hk : m.programKind
  · exact Or.inl hk
  · simp [hk] at hFee hHook hPD hNT
    right
    refine ⟨?_, ?_, ?_, hNT⟩
    · cases h1 : m.extensions.transferFee <;> simp_all
    · cases h2 : m.extensions.transferHook <;> simp_all
    · cases h3 : m.extensions.permanentDelegate <;> simp_all

/-- **Theorem**: Any `Tier0` mint satisfies `isSafeMint` (exact delivery + zero CPI reentrancy). -/
theorem tier0_implies_isSafeMint (m : Mint)
    (h : RiskTier.ofProfile (classifyMint m) = .tier0Safe) :
    isSafeMint m := by
  unfold RiskTier.ofProfile at h
  cases hpd : (classifyMint m).hasPermanentDelegate
  · cases hth : (classifyMint m).hasTransferHook
    · cases hnt : (classifyMint m).isNonTransferable
      · cases hfr : (classifyMint m).hasFreezeAuthority
        · cases htf : (classifyMint m).hasTransferFee
          · exact cleanProfile_implies_isSafeMint m htf hth hpd hnt
          · simp [hpd, hth, hnt, hfr, htf] at h
        · simp [hpd, hth, hnt, hfr] at h
      · simp [hpd, hth, hnt] at h
    · simp [hpd, hth] at h
  · simp [hpd] at h

/-- **Theorem**: Any `Tier4` mint is a Token-2022 mint with an active `permanentDelegate = some d`
    that bypasses vault PDA ownership checks (`token2022_permanent_delegate_bypasses_owner`). -/
theorem tier4_has_permanentDelegate (m : Mint)
    (h : RiskTier.ofProfile (classifyMint m) = .tier4PermanentDelegate) :
    m.programKind = .token2022 ∧ ∃ d, m.extensions.permanentDelegate = some d := by
  unfold RiskTier.ofProfile at h
  cases hpd : (classifyMint m).hasPermanentDelegate
  · simp [hpd] at h
    split at h; · cases h
    split at h; · cases h
    split at h <;> cases h
  · unfold classifyMint at hpd
    cases hk : m.programKind
    · simp [hk] at hpd
    · simp [hk] at hpd
      cases hd : m.extensions.permanentDelegate with
      | none => simp [hd] at hpd
      | some d => exact ⟨rfl, d, rfl⟩

end Solana.Protocols.TokenRisk
