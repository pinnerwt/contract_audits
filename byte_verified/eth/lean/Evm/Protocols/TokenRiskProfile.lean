/-
  Evm/Protocols/TokenRiskProfile.lean — EVM ERC-20 Token Risk Classification Layer

  Classifies every EVM ERC-20 / LST token into 5 ordered risk tiers:
    - `tier0Safe`: Pure immutable ERC-20 (exact delivery, non-rebasing, no hook, no blacklist)
    - `tier1FeeOnTransfer`: Non-zero transfer fee (breaks naive balance-accounting vaults)
    - `tier2BlacklistOrPausable`: Admin blacklist/pause (`USDC`, `USDT` — liquidation/exit DoS)
    - `tier3RebasingOrCallback`: Rebasing balance (`stETH`) or ERC-777 callback hook (reentrancy + rounding)
    - `tier4UpgradeableAdmin`: Upgradeable proxy or admin-controlled exchange rate (`wBETH`, `stETH`, `USDC`)
-/

import Evm.Protocols.Erc20

namespace Evm.Protocols.TokenRisk

open Evm.Protocols.Erc20

inductive RiskTier where
  | tier0Safe
  | tier1FeeOnTransfer
  | tier2BlacklistOrPausable
  | tier3RebasingOrCallback
  | tier4UpgradeableAdmin
  deriving DecidableEq, Repr, Inhabited

def classifyToken (t : TokenSpec) : RiskTier :=
  if t.flags.isUpgradeable then .tier4UpgradeableAdmin
  else if t.flags.isRebasing || t.flags.hasCallbackHook then .tier3RebasingOrCallback
  else if t.flags.hasBlacklist then .tier2BlacklistOrPausable
  else if t.flags.feeBps > 0 then .tier1FeeOnTransfer
  else .tier0Safe

/-- **Theorem**: Any `tier0Safe` token guarantees `isSafeErc20` (exact delivery, 0 hook, 0 rebase, 0 blacklist)
    and immutability (`isUpgradeable = false`). -/
theorem tier0_implies_safe_and_immutable (t : TokenSpec) (h : classifyToken t = .tier0Safe) :
    isSafeErc20 t ∧ t.flags.isUpgradeable = false := by
  unfold classifyToken at h
  cases hu : t.flags.isUpgradeable
  · cases hr : t.flags.isRebasing
    · cases hc : t.flags.hasCallbackHook
      · cases hb : t.flags.hasBlacklist
        · by_cases hf : t.flags.feeBps > 0
          · simp [hu, hr, hc, hb, hf] at h
          · have hf0 : t.flags.feeBps = 0 := by omega
            exact ⟨⟨hf0, hr, hc, hb⟩, rfl⟩
        · simp [hu, hr, hc, hb] at h
      · simp [hu, hr, hc] at h
    · simp [hu, hr] at h
  · simp [hu] at h

/-- Canonical TokenSpecs for the major assets across DefiLlama's Top 5 EVM protocols. -/
def specWeth   : TokenSpec := { tokenAddr := Evm.Vm.addr 0xC02a, flags := {} }
def specWstEth : TokenSpec := { tokenAddr := Evm.Vm.addr 0x7f39, flags := {} }  -- immutable ERC-20 wrapper!
def specStEth  : TokenSpec := { tokenAddr := Evm.Vm.addr 0xae7a, flags := { isRebasing := true, isUpgradeable := true } }
def specWBeth  : TokenSpec := { tokenAddr := Evm.Vm.addr 0xa2E3, flags := { isUpgradeable := true } }
def specUsdc   : TokenSpec := { tokenAddr := Evm.Vm.addr 0xA0b8, flags := { hasBlacklist := true, isUpgradeable := true } }
def specSsv    : TokenSpec := { tokenAddr := Evm.Vm.addr 0x9D65, flags := {} }

theorem canonical_risk_classifications :
    classifyToken specWeth   = .tier0Safe ∧
    classifyToken specWstEth = .tier0Safe ∧
    classifyToken specSsv    = .tier0Safe ∧
    classifyToken specStEth  = .tier4UpgradeableAdmin ∧
    classifyToken specWBeth  = .tier4UpgradeableAdmin ∧
    classifyToken specUsdc   = .tier4UpgradeableAdmin := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Evm.Protocols.TokenRisk
