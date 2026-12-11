import LeanSphincs.BytecodeFacts
import LeanSphincs.Bytes
import LeanSphincs.Call

/-!
# LeanSphincs: facts shared by the traces

Comparisons of words as natural numbers (the branch conditions of the summaries), and the bridge
from the EVM's words to the model's big-endian numbers (`toNat_div_eq`, `cdw_toNat`). All are
contract-independent: LIBRARY CANDIDATE: Reasoning.EVMWord.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanSphincs

/-! ### Branch conditions -/

theorem fromBool_ne_zero (b : Bool) : UInt256.fromBool b ≠ UInt256.ofNat 0 ↔ b = true := by
  cases b <;> decide

theorem u256_lt_ne_zero (a b : UInt256) : UInt256.lt a b ≠ UInt256.ofNat 0 ↔ a.toNat < b.toNat := by
  unfold UInt256.lt; rw [fromBool_ne_zero, decide_eq_true_iff]; rfl

theorem u256_gt_ne_zero (a b : UInt256) : UInt256.gt a b ≠ UInt256.ofNat 0 ↔ b.toNat < a.toNat := by
  unfold UInt256.gt; rw [fromBool_ne_zero, decide_eq_true_iff]; rfl

theorem u256_eq_ne_zero (a b : UInt256) : UInt256.eq a b ≠ UInt256.ofNat 0 ↔ a = b := by
  unfold UInt256.eq; rw [fromBool_ne_zero, decide_eq_true_iff]

theorem u256_isZero_ne_zero (a : UInt256) : UInt256.isZero a ≠ UInt256.ofNat 0 ↔ a = UInt256.ofNat 0 := by
  unfold UInt256.isZero UInt256.eq0; rw [fromBool_ne_zero, beq_iff_eq]; rfl

theorem u256_slt_ne_zero (a b : UInt256) : UInt256.slt a b ≠ UInt256.ofNat 0 ↔ UInt256.sltBool a b = true := by
  unfold UInt256.slt; rw [fromBool_ne_zero]

theorem lit_toNat (n : ℕ) (h : n < 2 ^ 256) : (UInt256.ofNat n).toNat = n := Nat.mod_eq_of_lt h

theorem u256_ne_zero_iff (a : UInt256) : a ≠ UInt256.ofNat 0 ↔ a.toNat ≠ 0 := by
  constructor
  · intro h h0; apply h; apply u256_inj; rw [h0]; rfl
  · intro h h0; apply h; rw [h0]; rfl

/-! ### Words as the model's numbers -/

open leanSphincs

theorem spec_toNat_append (l : List UInt8) (b : UInt8) :
    Spec.toNat (l ++ [b]) = 256 * Spec.toNat l + b.toNat := by
  simp [Spec.toNat, List.foldl_append]

/-- The top `k` bytes of a word, as the model reads them. -/
theorem toNat_div_eq (w : UInt256) (L : List UInt8) (k : ℕ) (hk : k ≤ 32) (hL : k ≤ L.length)
    (h : ∀ j < k, (L.getD j 0).toNat = wbyte w j) : w.toNat / 256 ^ (32 - k) = Spec.toNat (L.take k) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, List.take_zero]
    exact Nat.div_eq_of_lt (toNat_lt_256pow w)
  | succ k ih =>
    rw [← List.take_concat_get' L k (by omega), spec_toNat_append, ← ih (by omega) (by omega)
      (fun j hj => h j (by omega))]
    have hk' := h k (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hk'
    rw [hk']
    unfold wbyte
    rw [show 32 - k = (31 - k) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul,
      show 32 - (k + 1) = 31 - k by omega]
    omega

theorem getD_bytesAt (cd : ByteArray) (i n j : ℕ) (hj : j < n) :
    (Call.bytesAt cd i n).getD j 0 = mb cd (i + j) := by
  simp [Call.bytesAt, List.getD_eq_getElem?_getD, hj, mb]

theorem cdw_toNat (cd : ByteArray) (i : ℕ) :
    (uInt256OfByteArray (cd.readBytes i 32)).toNat = Call.wordAt cd i := by
  have := toNat_div_eq (uInt256OfByteArray (cd.readBytes i 32)) (Call.bytesAt cd i 32) 32 le_rfl
    (by simp [Call.bytesAt]) (fun j hj => by rw [getD_bytesAt _ _ _ _ hj, wbyte_calldataload _ _ _ hj])
  rw [show (Call.bytesAt cd i 32).take 32 = Call.bytesAt cd i 32 from
    List.take_of_length_le (by simp [Call.bytesAt])] at this
  simpa [Call.wordAt] using this

end LeanSphincs
