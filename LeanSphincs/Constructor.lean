import LeanSphincs.CreationBlocks_001
import LeanSphincs.BytecodeFacts
import LeanSphincs.Bytes

/-!
# LeanSphincs: the creation code deploys the runtime code

The creation code (26 bytes, then the runtime code) reverts when it is sent value, and otherwise
copies the 11,535 bytes after it to memory and returns them. `tail` is whatever follows the
creation code in the transaction's code; the contract has no constructor arguments.

The proof is three block summaries of `CreationBlocks_001.lean` (pcs 0, 10 and 21) and the fact
that the bytes the creation code copies are `leanSphincsBytecode` (`creation_runtime_list`, checked
by the kernel, and `copied_eq`).
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

open leanSphincsCreationBlocks

set_option linter.deprecated false

theorem creation_size : leanSphincsCreationBytecode.size = 11561 := by decide +kernel

theorem runtime_size : leanSphincsBytecode.size = 11535 := by decide +kernel

/-- The runtime code is the creation code from byte 26 on. -/
theorem creation_runtime_list :
    leanSphincsCreationBytecode.data.toList.drop 26 = leanSphincsBytecode.data.toList := by
  decide +kernel

theorem mb_eq_data (m : ByteArray) (i : ℕ) : mb m i = m.data.toList.getD i 0 := by
  simp [mb, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- What `RETURN` hands back: the 11,535 bytes `CODECOPY` put at 128. -/
theorem copied_eq (tail mem : ByteArray) :
    ((leanSphincsCreationBytecode ++ tail).write 26 mem 128 11535).readWithPadding 128 11535 =
      leanSphincsBytecode := by
  apply byteArray_ext_mb (by rw [readWithPadding_size, runtime_size])
  intro j hj
  rw [readWithPadding_size] at hj
  rw [mb_readWithPadding, if_pos hj,
    mb_write _ _ _ _ _ _ (by rw [ByteArray.size_append, creation_size]; omega),
    if_pos (by omega), mb_append, creation_size, if_pos (by omega),
    show 26 + (128 + j - 128) = 26 + j by omega, mb_eq_data, mb_eq_data, ← creation_runtime_list,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]


/-- **The creation code deploys the runtime code**, or reverts when sent value. -/
theorem leanSphincsCreation_deploys {σ σ₀ A I} {g : UInt256} {tail : ByteArray}
    (hcode : I.code = leanSphincsCreationBytecode ++ tail) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      if I.weiValue = UInt256.ofNat 0 then
        ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') leanSphincsBytecode)
      else ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o) := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := Sat256.ofUInt256 g) hcode
  by_cases hw : I.weiValue = UInt256.ofNat 0
  · rw [if_pos hw]
    have r := leanSphincsCreation_block_10 (by simp) (leanSphincsCreation_block_0_fallthrough (by simp) hw h0)
    rw [show (UInt256.ofNat 26).toNat = 26 from rfl, show (UInt256.ofNat 11535).toNat = 11535 from rfl,
      show (UInt256.ofNat 128).toNat = 128 from rfl, copied_eq] at r
    rcases r with hoog | ⟨s, hX, hsacc⟩
    · exact .inl (Xi_error_of_X (g := g) (by rw [← hcode] at hoog; exact hoog))
    · exact .inr ⟨_, _, by rw [Xi_success_of_X (g := g) (by rw [← hcode] at hX; exact hX), hsacc]⟩
  · rw [if_neg hw]
    rcases leanSphincsCreation_block_21 (by simp [leanSphincsCreation_block_0_taken_stack]) (leanSphincsCreation_block_0_taken (by simp) hw h0)
      with hoog | ⟨g', o, hX⟩
    · exact .inl (Xi_error_of_X (g := g) (by rw [← hcode] at hoog; exact hoog))
    · exact .inr ⟨g', o, Xi_revert_of_X (g := g) (by rw [← hcode] at hX; exact hX)⟩

end LeanSphincs
