import LeanSphincs.CreationBlocks_001
import LeanSphincs.BytecodeFacts

/-!
# LeanSphincs: the creation code deploys the runtime code

The creation code (26 bytes, then the runtime code) reverts when it is sent value, and otherwise
copies the 11,535 bytes after it to memory and returns them. `tail` is whatever follows the
creation code in the transaction's code; the contract has no constructor arguments.

The theorem is a stub: the proof is three block summaries of `CreationBlocks_001.lean` (pcs 0,
10 and 21) and the fact that the bytes the creation code copies are `leanSphincsBytecode`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

/-- **The creation code deploys the runtime code**, or reverts when sent value. -/
theorem leanSphincsCreation_deploys {σ σ₀ A I} {g : UInt256} {tail : ByteArray}
    (hcode : I.code = leanSphincsCreationBytecode ++ tail) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      if I.weiValue = UInt256.ofNat 0 then
        ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') leanSphincsBytecode)
      else ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o) := by
  sorry

end LeanSphincs
