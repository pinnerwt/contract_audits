/-
  Evm/Protocols/Erc20.lean — ERC-20 & Weird ERC-20 Semantic Model

  Models standard ERC-20 transfers alongside the exact real-world EVM token quirks
  that break DeFi protocol invariants:
    - Fee-on-transfer (`feeBps > 0`): recipient receives `amount - fee < amount`
    - Rebasing (`isRebasing = true`, e.g., Lido `stETH`): 1–2 wei share-rounding loss
      on transfer AND spontaneous balance changes (positive rewards or negative slashing!)
    - ERC-777 / ERC-1363 transfer callbacks (`hasCallbackHook = true`): intra-transfer reentrancy
    - Blacklist / Pausable (`hasBlacklist = true`, e.g., `USDC`, `USDT`): liquidation / withdraw DoS
    - Upgradeable proxy (`isUpgradeable = true`, e.g., `wBETH`, `stETH`, `USDC`): admin can alter logic/rate
-/

import Evm.Runtime.State

namespace Evm.Protocols.Erc20

open Evm.Vm
open Evm.Runtime

structure TokenFlags where
  feeBps          : Nat  := 0
  isRebasing      : Bool := false
  hasCallbackHook : Bool := false
  hasBlacklist    : Bool := false
  isUpgradeable   : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure TokenSpec where
  tokenAddr : Address
  decimals  : Nat := 18
  flags     : TokenFlags := {}
  deriving DecidableEq, Repr, Inhabited

/-- A token is strictly ERC-20 standard-safe iff it has 0 transfer fee, is non-rebasing,
    has no transfer callback hook, and cannot blacklist recipients. -/
def isSafeErc20 (t : TokenSpec) : Prop :=
  t.flags.feeBps = 0 ∧
  t.flags.isRebasing = false ∧
  t.flags.hasCallbackHook = false ∧
  t.flags.hasBlacklist = false

/-- Net amount delivered to recipient on `transfer(to, amount)` under `TokenSpec`.
    Models both fee-on-transfer deduction and rebasing 1-wei share rounding loss. -/
def deliveredAmount (t : TokenSpec) (amount : Nat) : Nat :=
  let afterFee := amount - (amount * t.flags.feeBps) / 10000
  if t.flags.isRebasing && afterFee > 0 then afterFee - 1 else afterFee

/-- **Theorem**: Any `isSafeErc20` token delivers the exact requested `amount` (`deliveredAmount = amount`). -/
theorem safeErc20_exact_delivery (t : TokenSpec) (amount : Nat) (h : isSafeErc20 t) :
    deliveredAmount t amount = amount := by
  rcases h with ⟨hfee, hreb, _, _⟩
  unfold deliveredAmount
  simp [hfee, hreb]

/-- **Counterexample Theorem**: Any rebasing token (like Lido `stETH`) can deliver strictly less
    than `amount` due to 1–2 wei share-rounding truncation! -/
theorem rebasing_token_short_delivery (t : TokenSpec) (hreb : t.flags.isRebasing = true)
    (hfee : t.flags.feeBps = 0) (amount : Nat) (hpos : amount > 0) :
    deliveredAmount t amount < amount := by
  unfold deliveredAmount
  simp [hfee, hreb, hpos]
  omega

/-- **Counterexample Theorem**: Any fee-on-transfer token with `feeBps ≥ 100` (1%) and `amount ≥ 100`
    delivers strictly less than `amount`. -/
theorem fee_on_transfer_short_delivery (t : TokenSpec) (hfee : t.flags.feeBps ≥ 100)
    (amount : Nat) (hamt : amount ≥ 100) :
    deliveredAmount t amount < amount := by
  unfold deliveredAmount
  have hmul : amount * t.flags.feeBps ≥ 10000 := Nat.mul_le_mul hamt hfee
  have hdiv : (amount * t.flags.feeBps) / 10000 ≥ 1 := Nat.div_pos hmul (by decide)
  dsimp only
  split <;> omega

end Evm.Protocols.Erc20
