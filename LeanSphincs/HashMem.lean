import LeanSphincs.Bytes
import LeanSphincs.Pure

/-!
# LeanSphincs: memory and hash values

The traces state memory by the bytes it holds (`memHas`) and a hash value by the top 18 bytes of
the word that carries it (`wrep`); the other 14 bytes of such a word never enter a hash.
`kec_wrep` is `KECCAK256` over memory that holds a known list, `mb_wword` is `MSTORE`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanSphincs

open leanSphincs leanSphincs.Spec

set_option linter.deprecated false

/-- Memory `m` holds `L` from `a` on. -/
def memHas (m : ByteArray) (a : ℕ) (L : List UInt8) : Prop :=
  ∀ i < L.length, mb m (a + i) = L.getD i 0

/-- The word `w` carries the hash value `D`: its top 18 bytes. -/
def wrep (w : UInt256) (D : List UInt8) : Prop :=
  D.length = 18 ∧ ∀ j < 18, UInt8.ofNat (wbyte w j) = D.getD j 0

theorem wrep_len {w : UInt256} {D : List UInt8} (h : wrep w D) : D.length = 18 := h.1

theorem memHas_nil (m : ByteArray) (a : ℕ) : memHas m a [] := fun i h => absurd h (by simp)

theorem memHas_append {m : ByteArray} {a : ℕ} {L1 L2 : List UInt8} :
    memHas m a (L1 ++ L2) ↔ memHas m a L1 ∧ memHas m (a + L1.length) L2 := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at this
    · have := h (L1.length + i) (by simp; omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD, ← Nat.add_assoc] at this
  · rintro ⟨h1, h2⟩ i hi
    simp only [List.length_append] at hi
    rw [List.getD_eq_getElem?_getD]
    by_cases hl : i < L1.length
    · rw [List.getElem?_append_left hl, ← List.getD_eq_getElem?_getD]; exact h1 i hl
    · rw [List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
      have := h2 (i - L1.length) (by omega)
      rwa [show a + L1.length + (i - L1.length) = a + i by omega] at this

theorem memHas_singleton {m : ByteArray} {a : ℕ} {b : UInt8} : memHas m a [b] ↔ mb m a = b := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h i hi; simp at hi; subst hi; simpa using h

theorem memHas_congr {m m' : ByteArray} {a : ℕ} {L : List UInt8}
    (h : ∀ i, a ≤ i → i < a + L.length → mb m' i = mb m i) (hm : memHas m a L) : memHas m' a L :=
  fun i hi => by rw [h (a + i) (by omega) (by omega)]; exact hm i hi

theorem readWithPadding_of_memHas {m : ByteArray} {a : ℕ} {L : List UInt8} (h : memHas m a L) :
    m.readWithPadding a L.length = ⟨L.toArray⟩ := by
  apply byteArray_ext_mb (by rw [readWithPadding_size]; simp [ByteArray.size])
  intro j hj
  rw [readWithPadding_size] at hj
  rw [mb_readWithPadding, if_pos hj, h j hj]
  simp [mb, List.getD_eq_getElem?_getD]

/-- `KECCAK256` of memory that holds `L`: the word carries the first 18 bytes of the digest. -/
theorem kec_wrep {m : ByteArray} {a : UInt256} {n : UInt256} {L : List UInt8}
    (h : memHas m a.toNat L) (hn : n.toNat = L.length) :
    wrep (keccakWord a n m) ((KEC ⟨L.toArray⟩).toList.take 18) := by
  refine ⟨by rw [List.length_take, EVM.byteArray_toList_eq_data, Array.length_toList, ByteArray.size_data, Reasoning.Theory.keccak_size]; rfl, fun j hj => ?_⟩
  rw [wbyte_keccakWord _ _ _ _ (by omega), hn, readWithPadding_of_memHas h, UInt8.ofNat_toNat,
    mb_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

/-- `MSTORE` of a word at `d`. -/
theorem mb_wword (w : UInt256) (m : ByteArray) (d i : ℕ) :
    mb (w.toByteArray.write 0 m d 32) i =
      if d ≤ i ∧ i < d + 32 then UInt8.ofNat (wbyte w (i - d)) else mb m i := by
  rw [mb_write _ _ _ _ _ _ (by rw [Reasoning.Theory.toByteArray_size])]
  split_ifs with h
  · rw [mb_toByteArray, if_pos (by omega), Nat.zero_add]
  · rfl

/-- A word that carries `D`, stored at `d`, puts `D` at `d`. -/
theorem memHas_wword {w : UInt256} {D : List UInt8} (hw : wrep w D) (m : ByteArray) (d : ℕ) :
    memHas (w.toByteArray.write 0 m d 32) d D := by
  intro i hi
  rw [hw.1] at hi
  rw [mb_wword, if_pos (by omega), Nat.add_sub_cancel_left]; exact hw.2 i hi

/-- `MSTORE` leaves the bytes outside its 32. -/
theorem mb_wword_out (w : UInt256) (m : ByteArray) (d i : ℕ) (h : i < d ∨ d + 32 ≤ i) :
    mb (w.toByteArray.write 0 m d 32) i = mb m i := by
  rw [mb_wword, if_neg (by omega)]

/-- `thP` is the top 18 bytes of the digest of `P`, the address and the payload. -/
theorem thP_eq (P a x : Bytes) : Pure.thP P a x = (KEC ⟨(P ++ a ++ x).toArray⟩).toList.take 18 := rfl

/-- The word `w` is the 32 bytes `L`. -/
def wb32 (w : UInt256) (L : List UInt8) : Prop :=
  L.length = 32 ∧ ∀ j < 32, UInt8.ofNat (wbyte w j) = L.getD j 0

/-- A word stored at `d` puts its bytes at `d`. -/
theorem memHas_wb32 {w : UInt256} {L : List UInt8} (hw : wb32 w L) (m : ByteArray) (d : ℕ) :
    memHas (w.toByteArray.write 0 m d 32) d L := by
  intro i hi
  rw [hw.1] at hi
  rw [mb_wword, if_pos (by omega), Nat.add_sub_cancel_left]; exact hw.2 i hi

theorem memHas_take {m : ByteArray} {a : ℕ} {L : List UInt8} (h : memHas m a L) (n : ℕ) :
    memHas m a (L.take n) := (memHas_append.mp (by rwa [List.take_append_drop])).1

theorem memHas_drop {m : ByteArray} {a : ℕ} {L : List UInt8} (h : memHas m a L) (n : ℕ) (hn : n ≤ L.length) :
    memHas m (a + n) (L.drop n) := by
  have := (memHas_append.mp (show memHas m a (L.take n ++ L.drop n) by rwa [List.take_append_drop])).2
  rwa [List.length_take, Nat.min_eq_left hn] at this

theorem getD_mid (A B : List UInt8) (x : UInt8) (j : ℕ) :
    (A ++ [x] ++ B).getD j 0 =
      if j < A.length then A.getD j 0 else if j = A.length then x else B.getD (j - A.length - 1) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.append_assoc, List.getElem?_append_right (by omega), List.singleton_append,
      show j - A.length = (j - A.length - 1) + 1 by omega, List.getElem?_cons_succ, Nat.add_sub_cancel]

/-- OR-ing a byte at position 19 into a word whose byte 19 is zero: the type field of an address. -/
theorem wb32_lor {w : UInt256} {A B : List UInt8} (hA : A.length = 19) (hw : wb32 w (A ++ [0] ++ B))
    (t : ℕ) (ht : t < 256) : wb32 (UInt256.lor w (UInt256.ofNat (t * 2 ^ 96))) (A ++ [UInt8.ofNat t] ++ B) := by
  refine ⟨by have := hw.1; simp at this ⊢; omega, fun j hj => ?_⟩
  have h := hw.2 j hj
  rw [getD_mid] at h ⊢
  rw [wbyte_lor, wbyte_ofNat _ _ (by
    calc t * 2 ^ 96 < 256 * 2 ^ 96 := by omega
      _ < 2 ^ 256 := by norm_num)]
  have hlt := wbyte_lt w j
  by_cases hj19 : j = 19
  · subst hj19
    rw [if_neg (by omega), if_pos hA.symm] at h ⊢
    rw [show (31 - 19 : ℕ) = 12 by rfl, show (2 : ℕ) ^ 96 = 256 ^ 12 by norm_num,
      Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt ht]
    have h0 : wbyte w 19 = 0 := by
      have := congrArg UInt8.toNat h
      rw [UInt8.toNat_ofNat'] at this
      norm_num at this
      omega
    rw [h0, Nat.zero_or]
  · have hz : t * 2 ^ 96 / 256 ^ (31 - j) % 256 = 0 := by
      rcases Nat.lt_or_gt_of_ne hj19 with hl | hg
      · rw [Nat.div_eq_of_lt (by
          calc t * 2 ^ 96 < 256 * 2 ^ 96 := by omega
            _ = 256 ^ 13 := by norm_num
            _ ≤ 256 ^ (31 - j) := Nat.pow_le_pow_right (by norm_num) (by omega))]
      · obtain ⟨e, he⟩ : ∃ e, 31 - j + e = 12 := ⟨12 - (31 - j), by omega⟩
        rw [show (2 : ℕ) ^ 96 = 256 ^ (31 - j) * 256 ^ e by rw [← pow_add, he]; norm_num,
          ← Nat.mul_assoc, Nat.mul_comm t, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [hz, Nat.or_zero]
    split_ifs at h ⊢ <;> first | exact h | omega

/-- A calldata word whose top bytes are `D`. -/
theorem wrep_cdl {cd : ByteArray} {s : ℕ} {D : List UInt8} (hD : D.length = 18) (h : memHas cd s D) :
    wrep (uInt256OfByteArray (cd.readBytes s 32)) D :=
  ⟨hD, fun j hj => by rw [wbyte_calldataload _ _ _ (by omega), UInt8.ofNat_toNat, h j (by omega)]⟩

end LeanSphincs
