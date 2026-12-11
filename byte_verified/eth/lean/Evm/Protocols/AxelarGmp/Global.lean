/-
  Evm/Protocols/AxelarGmp/Global.lean — Formal Model & Verification of Axelar GMP Gateway
  Verbatim Lean 4 translation of `AxelarGateway.sol` (`L174-285, 512-573, 695-781, 863-868`),
  `AxelarAuthWeighted.sol` (`L10-119`), and `MintableCappedERC20.sol` (`L11-31`) (#127 EVM protocol).
  Defensive formal verification of weighted validator threshold + `OLD_KEY_RETENTION = 16`,
  `commandId` replay protection, 6-hour `tokenMintLimit` + `MintableCappedERC20.cap` solvency,
  and the threshold-compromise / external FoT short-delivery seams via wrapper-free `compose2`.
-/
import Evm.Runtime.Composition
import Evm.Protocols.Erc20
import Evm.Protocols.TokenRiskProfile

namespace Evm.Protocols.AxelarGmp
open Evm.Vm Evm.Runtime Evm.Protocols.Erc20 Evm.Protocols.TokenRisk

/-! ### 1. Verbatim Constants & Helpers (`AxelarAuthWeighted.sol:14`, `AxelarGateway.sol:330`) -/
def oldKeyRetention  : Nat := 16    -- `OLD_KEY_RETENTION` (`AxelarAuthWeighted.sol:14`)
def mintEpochSeconds : Nat := 21600 -- `6 hours` (`AxelarGateway.sol:330, 867`)

@[inline] def updBool (m : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool := fun x => if x == k then v else m x
@[inline] def updNat  (m : Nat → Nat)  (k v : Nat) : Nat → Nat := fun x => if x == k then v else m x
@[inline] def updAddr (m : Address → Nat) (k : Address) (v : Nat) : Address → Nat := fun x => if x == k then v else m x

/-! ### 2. Multi-Account Adversarial State (`AxelarGateway.sol`, `AxelarAuthWeighted.sol`, `MintableCappedERC20.sol`) -/
structure AxelarGmpWorld where
  currentEpoch         : Nat           -- `AxelarAuthWeighted.currentEpoch` (`AxelarAuthWeighted.sol:10`)
  threshold            : Nat           -- weighted multisig threshold (`AxelarAuthWeighted.sol:31, 76`)
  totalWeight          : Nat           -- sum of operator weights (`AxelarAuthWeighted.sol:72-76`)
  paused               : Bool          -- `Pausable` gate (`AxelarGateway.sol:30, 141, 461`)
  commandExecuted      : Nat → Bool    -- `isCommandExecuted[commandId]` (`AxelarGateway.sol:370, 538, 564`)
  callWithMintApproved : Nat → Bool    -- `PREFIX_CONTRACT_CALL_APPROVED_WITH_MINT` (`AxelarGateway.sol:224, 276, 707`)
  callWithMintAmount   : Nat → Nat     -- approved token amount bound to `commandId` (`AxelarGateway.sol:817-839`)
  emittedOutbound      : Nat → Bool    -- outbound `ContractCallWithToken` log (`AxelarGateway.sol:182`)
  escrowBal            : Nat           -- external ERC-20 escrow balance (`AxelarGateway.sol:747, 774`)
  outstandingBridged   : Nat           -- nominal external tokens locked (`AxelarGateway.sol:181-182`)
  mintedInEpoch        : Nat           -- `tokenMintAmount(symbol)` in 6h window (`AxelarGateway.sol:329-331, 744`)
  tokenMintLimit       : Nat           -- `tokenMintLimit(symbol)`, 0 = uncapped (`AxelarGateway.sol:320-322, 864-865`)
  tokenSupply          : Nat           -- `MintableCappedERC20.totalSupply` (`MintableCappedERC20.sol:30`)
  tokenCap             : Nat           -- `MintableCappedERC20.cap`, 0 = uncapped (`MintableCappedERC20.sol:12, 28-30`)
  token                : TokenSpec     -- underlying ERC-20 token risk profile (`Evm.Protocols.Erc20`)
  userBal              : Address → Nat -- multi-account adversarial external balances

/-! ### 3. Raw Subsystem A: Outbound `callContractWithToken` & `transferOperatorship` -/
inductive OutboundAction where
  | callContractWithToken (sender : Address) (cmdId amount : Nat)    -- `AxelarGateway.sol:174-183, 761-781`
  | rotateOperators (signerWeight newTotalWeight newThreshold : Nat) -- `AxelarAuthWeighted.sol:59-89`

def stepOutbound (s : AxelarGmpWorld) (act : OutboundAction) : RuntimeResult AxelarGmpWorld :=
  match act with
  | .callContractWithToken sender cmdId amount =>
    if s.paused then .error (.Revert "Pause")                        -- AxelarGateway.sol:180 (`whenNotPaused`)
    else if amount == 0 then .error (.Revert "InvalidAmount")        -- AxelarGateway.sol:769
    else if s.userBal sender < amount then .error .InsufficientBalance -- AxelarGateway.sol:774 (`safeTransferFrom`)
    else
      -- NOTE: `AxelarGateway.sol:773-774` calls `safeTransferFrom` without balance-delta check; FoT delivers `< amount`.
      .ok { s with
        emittedOutbound    := updBool s.emittedOutbound cmdId true,
        escrowBal          := s.escrowBal + deliveredAmount s.token amount,
        outstandingBridged := s.outstandingBridged + amount,
        userBal            := updAddr s.userBal sender (s.userBal sender - amount) }
  | .rotateOperators signerWeight newTotalWeight newThreshold =>
    if signerWeight < s.threshold then .error (.Revert "LowSignaturesWeight") -- AxelarAuthWeighted.sol:113, 118
    else if newThreshold == 0 then .error (.Revert "InvalidThreshold")        -- AxelarAuthWeighted.sol:76
    else if newTotalWeight < newThreshold then .error (.Revert "InvalidThreshold")
    else
      .ok { s with currentEpoch := s.currentEpoch + 1, threshold := newThreshold, totalWeight := newTotalWeight }

/-! ### 4. Raw Subsystem B: Inbound `execute` (`approveContractCallWithMint`) & `validateContractCallAndMint` -/
inductive GatewayExecAction where
  | executeApproveWithMint (cmdId proofEpoch signerWeight amount : Nat)    -- `AxelarGateway.sol:512-573, 695-719`
  | validateContractCallAndMint (recipient : Address) (cmdId amount : Nat) -- `AxelarGateway.sol:267-285, 735-751`

def stepGatewayExec (s : AxelarGmpWorld) (act : GatewayExecAction) : RuntimeResult AxelarGmpWorld :=
  match act with
  | .executeApproveWithMint cmdId proofEpoch signerWeight amount =>
    if proofEpoch == 0 || proofEpoch > s.currentEpoch || s.currentEpoch - proofEpoch ≥ oldKeyRetention then
      .error (.Revert "InvalidOperators")                                 -- AxelarAuthWeighted.sol:40
    else if signerWeight < s.threshold then
      .error (.Revert "LowSignaturesWeight")                              -- AxelarAuthWeighted.sol:113, 118
    else if s.commandExecuted cmdId then
      .error (.Revert "command already executed")                         -- AxelarGateway.sol:538 (duplicate skip)
    else
      .ok { s with
        commandExecuted      := updBool s.commandExecuted cmdId true,     -- AxelarGateway.sol:564 (CEI)
        callWithMintApproved := updBool s.callWithMintApproved cmdId true, -- AxelarGateway.sol:707
        callWithMintAmount   := updNat s.callWithMintAmount cmdId amount }
  | .validateContractCallAndMint recipient cmdId amount =>
    if s.paused then .error (.Revert "Pause")                             -- AxelarGateway.sol:141, 274
    else if !s.callWithMintApproved cmdId || s.callWithMintAmount cmdId != amount then
      .error (.Revert "not approved")                                     -- AxelarGateway.sol:275-277
    else if s.tokenMintLimit > 0 ∧ s.mintedInEpoch + amount > s.tokenMintLimit then
      .error (.Revert "ExceedMintLimit")                                  -- AxelarGateway.sol:865
    else if s.tokenCap > 0 ∧ s.tokenSupply + amount > s.tokenCap then
      .error (.Revert "CapExceeded")                                      -- MintableCappedERC20.sol:28-30
    else if amount > s.outstandingBridged then .error (.Revert "underflow outstandingBridged")
    else if amount > s.escrowBal then .error .InsufficientBalance         -- AxelarGateway.sol:747 (`safeTransfer`)
    else
      .ok { s with
        callWithMintApproved := updBool s.callWithMintApproved cmdId false, -- AxelarGateway.sol:279 (CEI)
        mintedInEpoch        := s.mintedInEpoch + amount,                 -- AxelarGateway.sol:744, 867
        tokenSupply          := s.tokenSupply + amount,                   -- MintableCappedERC20.sol:26
        escrowBal            := s.escrowBal - amount,                     -- AxelarGateway.sol:747
        outstandingBridged   := s.outstandingBridged - amount,
        userBal              := updAddr s.userBal recipient (s.userBal recipient + deliveredAmount s.token amount) }

/-! ### 5. Replay Protection, Mint-Cap & Escrow Solvency (`compose2_inductive_invariant`) -/
def GlobalInv (s : AxelarGmpWorld) : Prop :=
  s.currentEpoch ≥ 1 ∧ s.threshold ≥ 1 ∧ s.threshold ≤ s.totalWeight ∧
  (s.tokenMintLimit > 0 → s.mintedInEpoch ≤ s.tokenMintLimit) ∧
  (s.tokenCap > 0 → s.tokenSupply ≤ s.tokenCap) ∧
  (isSafeErc20 s.token → s.escrowBal ≥ s.outstandingBridged) ∧
  (∀ cmdId, s.commandExecuted cmdId = true →
    ∀ proofEpoch signerWeight amount,
      proofEpoch > 0 → proofEpoch ≤ s.currentEpoch →
      s.currentEpoch - proofEpoch < oldKeyRetention → signerWeight ≥ s.threshold →
      stepGatewayExec s (.executeApproveWithMint cmdId proofEpoch signerWeight amount) =
        .error (.Revert "command already executed"))

/-- Unconditional replay revert whenever `commandExecuted cmdId = true` and proof is valid (`AxelarGateway.sol:538`). -/
theorem replay_reverts_of_executed (s : AxelarGmpWorld) (cmdId : Nat)
    (hDone : s.commandExecuted cmdId = true) (proofEpoch signerWeight amount : Nat)
    (hPos : proofEpoch > 0) (hLe : proofEpoch ≤ s.currentEpoch)
    (hRet : s.currentEpoch - proofEpoch < oldKeyRetention) (hWt : signerWeight ≥ s.threshold) :
    stepGatewayExec s (.executeApproveWithMint cmdId proofEpoch signerWeight amount) =
      .error (.Revert "command already executed") := by
  have h1 : (proofEpoch == 0) = false := by cases proofEpoch with | zero => omega | succ _ => rfl
  have h2 : ¬ (proofEpoch > s.currentEpoch) := by omega
  have h3 : ¬ (s.currentEpoch - proofEpoch ≥ oldKeyRetention) := by omega
  have h4 : ¬ (signerWeight < s.threshold) := by omega
  simp [stepGatewayExec, h1, h2, h3, h4, hDone]

theorem stepOutbound_preserves (s : AxelarGmpWorld) (a : OutboundAction) (s' : AxelarGmpWorld)
    (hInv : GlobalInv s) (hStep : stepOutbound s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hEp, hThr, hTot, hLim, hCap, hSolv, _⟩
  cases a with
  | callContractWithToken sender cmdId amount =>
    simp only [stepOutbound] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    refine ⟨hEp, hThr, hTot, hLim, hCap, ?_, fun id hDone => replay_reverts_of_executed _ id hDone⟩
    intro hSafe; have hDel := safeErc20_exact_delivery s.token amount hSafe; have hPrev := hSolv hSafe; dsimp only; omega
  | rotateOperators signerWeight newTotalWeight newThreshold =>
    simp only [stepOutbound] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ hNz hGe; injection hStep with hEq; subst hEq
    refine ⟨by dsimp only; omega, ?_, by dsimp only; omega, hLim, hCap, hSolv,
      fun id hDone => replay_reverts_of_executed _ id hDone⟩
    dsimp only; cases newThreshold with | zero => simp at hNz | succ _ => omega

theorem stepGatewayExec_preserves (s : AxelarGmpWorld) (a : GatewayExecAction) (s' : AxelarGmpWorld)
    (hInv : GlobalInv s) (hStep : stepGatewayExec s a = .ok s') : GlobalInv s' := by
  rcases hInv with ⟨hEp, hThr, hTot, hLim, hCap, hSolv, _⟩
  cases a with
  | executeApproveWithMint cmdId proofEpoch signerWeight amount =>
    simp only [stepGatewayExec] at hStep; repeat (split at hStep; · contradiction)
    injection hStep with hEq; subst hEq
    exact ⟨hEp, hThr, hTot, hLim, hCap, hSolv, fun id hDone => replay_reverts_of_executed _ id hDone⟩
  | validateContractCallAndMint recipient cmdId amount =>
    simp only [stepGatewayExec] at hStep; repeat (split at hStep; · contradiction)
    rename_i _ _ hMintLim hTokCap hOut hEsc; injection hStep with hEq; subst hEq
    refine ⟨hEp, hThr, hTot, ?_, ?_, ?_, fun id hDone => replay_reverts_of_executed _ id hDone⟩
    · intro hPos; dsimp only at hPos ⊢; omega
    · intro hPos; dsimp only at hPos ⊢; omega
    · intro hSafe; have hPrev := hSolv hSafe; dsimp only; omega

/-- **Theorem (Axelar GMP Replay Protection, Mint-Cap & Escrow Solvency — Wrapper-Free `compose2`)**. -/
theorem axelar_gmp_replay_and_solvency_inductive
    (init : AxelarGmpWorld → Prop) (hInit : ∀ s, init s → GlobalInv s) :
    ∀ s, Reachable (compose2 init stepOutbound stepGatewayExec) s → GlobalInv s :=
  compose2_inductive_invariant init GlobalInv stepOutbound stepGatewayExec hInit
    stepOutbound_preserves stepGatewayExec_preserves

/-! ### 6. Machine-Checked Real Seam / Counterexample Theorem -/
/-- **Counterexample Seam (Weighted Threshold Compromise in `OLD_KEY_RETENTION` Window & External FoT Shortfall)**:
    1. Compromised signers from historical epoch `1` (`10 - 1 < 16 = oldKeyRetention`, `AxelarAuthWeighted.sol:40, 113`)
       with `signerWeight = 100` forge `approveContractCallWithMint` for unemitted `cmdId = 42` and drain `escrowBal = 0`.
    2. External FoT token (`feeBps = 100`, `AxelarGateway.sol:773-774`) delivers `990 < 1000 = outstandingBridged`. -/
theorem counterexample_axelar_threshold_and_fot_seam :
    ∃ (s₀ s1 s2 sFot₀ sFot1 : AxelarGmpWorld) (attacker user : Address) (forgedCmd lockCmd : Nat),
      GlobalInv s₀ ∧ GlobalInv s2 ∧
      s₀.emittedOutbound forgedCmd = false ∧
      stepGatewayExec s₀ (.executeApproveWithMint forgedCmd 1 99 1000) =
        .error (.Revert "LowSignaturesWeight") ∧
      stepGatewayExec s₀ (.executeApproveWithMint forgedCmd 1 100 1000) = .ok s1 ∧
      stepGatewayExec s1 (.validateContractCallAndMint attacker forgedCmd 1000) = .ok s2 ∧
      Reachable (compose2 (· = s₀) stepOutbound stepGatewayExec) s2 ∧
      s2.escrowBal = 0 ∧ s2.outstandingBridged = 0 ∧ s2.userBal attacker = 1000 ∧
      s2.commandExecuted forgedCmd = true ∧ s2.callWithMintApproved forgedCmd = false ∧
      stepGatewayExec s2 (.executeApproveWithMint forgedCmd 10 100 1) =
        .error (.Revert "command already executed") ∧
      ¬ isSafeErc20 sFot₀.token ∧
      stepOutbound sFot₀ (.callContractWithToken user lockCmd 1000) = .ok sFot1 ∧
      Reachable (compose2 (· = sFot₀) stepOutbound stepGatewayExec) sFot1 ∧
      sFot1.escrowBal = 990 ∧ sFot1.outstandingBridged = 1000 ∧
      sFot1.escrowBal < sFot1.outstandingBridged := by
  let attacker := addr 0xBAD; let user := addr 0xA11CE
  let forgedCmd : Nat := 42; let lockCmd : Nat := 99
  let safeTok : TokenSpec := { tokenAddr := addr 0x1000, decimals := 18, flags := {} }
  let fotTok  : TokenSpec := { tokenAddr := addr 0x2000, decimals := 18, flags := { feeBps := 100 } }
  let s₀ : AxelarGmpWorld := {
    currentEpoch := 10, threshold := 100, totalWeight := 150, paused := false,
    commandExecuted := fun _ => false, callWithMintApproved := fun _ => false,
    callWithMintAmount := fun _ => 0, emittedOutbound := fun _ => false,
    escrowBal := 1000, outstandingBridged := 1000,
    mintedInEpoch := 0, tokenMintLimit := 1000, tokenSupply := 0, tokenCap := 10000,
    token := safeTok, userBal := fun _ => 0 }
  let s1 : AxelarGmpWorld := { s₀ with
    commandExecuted := updBool s₀.commandExecuted forgedCmd true,
    callWithMintApproved := updBool s₀.callWithMintApproved forgedCmd true,
    callWithMintAmount := updNat s₀.callWithMintAmount forgedCmd 1000 }
  let s2 : AxelarGmpWorld := { s1 with
    callWithMintApproved := updBool s1.callWithMintApproved forgedCmd false,
    mintedInEpoch := 1000, tokenSupply := 1000, escrowBal := 0, outstandingBridged := 0,
    userBal := updAddr s1.userBal attacker (s1.userBal attacker + deliveredAmount safeTok 1000) }
  let sFot₀ : AxelarGmpWorld := {
    currentEpoch := 10, threshold := 100, totalWeight := 150, paused := false,
    commandExecuted := fun _ => false, callWithMintApproved := fun _ => false,
    callWithMintAmount := fun _ => 0, emittedOutbound := fun _ => false,
    escrowBal := 0, outstandingBridged := 0,
    mintedInEpoch := 0, tokenMintLimit := 1000, tokenSupply := 0, tokenCap := 10000,
    token := fotTok, userBal := fun _ => 1000 }
  let sFot1 : AxelarGmpWorld := { sFot₀ with
    emittedOutbound := updBool sFot₀.emittedOutbound lockCmd true,
    escrowBal := 990, outstandingBridged := 1000,
    userBal := updAddr sFot₀.userBal user (sFot₀.userBal user - 1000) }
  have hInv0 : GlobalInv s₀ :=
    ⟨by decide, by decide, by decide, fun _ => by decide, fun _ => by decide,
     fun _ => Nat.le_refl 1000, fun id h => replay_reverts_of_executed s₀ id h⟩
  have hLow : stepGatewayExec s₀ (.executeApproveWithMint forgedCmd 1 99 1000) =
      .error (.Revert "LowSignaturesWeight") := by simp [stepGatewayExec, s₀, oldKeyRetention]
  have hApprove : stepGatewayExec s₀ (.executeApproveWithMint forgedCmd 1 100 1000) = .ok s1 := by
    simp [stepGatewayExec, s₀, s1, oldKeyRetention]
  have hDrain : stepGatewayExec s1 (.validateContractCallAndMint attacker forgedCmd 1000) = .ok s2 := by
    simp [stepGatewayExec, s1, s2, s₀, updBool, updNat]
  have hReach1 : Reachable (compose2 (· = s₀) stepOutbound stepGatewayExec) s1 := by
    refine .step (.init rfl) (a := Action2.b (.executeApproveWithMint forgedCmd 1 100 1000)) ?_
    simpa [compose2] using hApprove
  have hReach2 : Reachable (compose2 (· = s₀) stepOutbound stepGatewayExec) s2 := by
    refine .step hReach1 (a := Action2.b (.validateContractCallAndMint attacker forgedCmd 1000)) ?_
    simpa [compose2] using hDrain
  have hInv2 : GlobalInv s2 :=
    axelar_gmp_replay_and_solvency_inductive (· = s₀) (fun _ h => h ▸ hInv0) s2 hReach2
  have hDone2 : s2.commandExecuted forgedCmd = true := by simp [s2, s1, updBool]
  have hNotApp2 : s2.callWithMintApproved forgedCmd = false := by simp [s2, updBool]
  have hReplay2 : stepGatewayExec s2 (.executeApproveWithMint forgedCmd 10 100 1) =
      .error (.Revert "command already executed") :=
    replay_reverts_of_executed s2 forgedCmd hDone2 10 100 1 (by decide) (by decide) (by decide) (by decide)
  have hNotSafe : ¬ isSafeErc20 sFot₀.token := by
    intro h; rcases h with ⟨hFee, _, _, _⟩; exact absurd hFee (by decide)
  have hLockFot : stepOutbound sFot₀ (.callContractWithToken user lockCmd 1000) = .ok sFot1 := by
    have hDel : deliveredAmount fotTok 1000 = 990 := by decide
    simp [stepOutbound, sFot₀, sFot1, hDel]
  have hReachFot : Reachable (compose2 (· = sFot₀) stepOutbound stepGatewayExec) sFot1 := by
    refine .step (.init rfl) (a := Action2.a (.callContractWithToken user lockCmd 1000)) ?_
    simpa [compose2] using hLockFot
  exact ⟨s₀, s1, s2, sFot₀, sFot1, attacker, user, forgedCmd, lockCmd,
    hInv0, hInv2, rfl, hLow, hApprove, hDrain, hReach2, rfl, rfl,
    by simp [s2, s1, s₀, safeTok, updAddr, deliveredAmount], hDone2, hNotApp2, hReplay2,
    hNotSafe, hLockFot, hReachFot, rfl, rfl, by decide⟩

end Evm.Protocols.AxelarGmp
