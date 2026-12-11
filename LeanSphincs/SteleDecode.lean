import LeanSphincs.SteleVerify

/-!
# Decoding the calldata of `verify`

The configuration decodes calldata as solc 0.8 does (`.solc08Calldata []`). `decode_eq` computes what
it gives for `verify(bytes32,bytes32,bytes32,bytes32,bytes)`: the store `store cd` of the words at 4, 36,
68, 100 and the signature, under the conditions `Call.decode?` states (less the selector and the call
value, which dispatch and the body check).
-/

open Stele ABI ABI.Solc08Calldata
open leanSphincs.Spec (toNat)
namespace LeanSphincs.SteleProof

theorem wm : EVM.wordModulus = 2 ^ 256 := rfl

theorem rb_list (l : List UInt8) (s n : ℕ) :
    (l.drop s).take n ++ List.replicate (n - ((l.drop s).take n).length) 0 =
      (List.range n).map fun k ↦ l.getD (s + k) 0 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_append, List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop, List.getElem_replicate, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD]
    split
    · rw [List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getElem?_eq_none (by omega)]; rfl

theorem toList_getD (cd : ByteArray) (i : ℕ) : cd.toList.getD i 0 = cd.data.getD i 0 := by
  rw [EVM.byteArray_toList_eq_data]; simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

theorem readBytes_eq (cd : ByteArray) (s n : ℕ) (hs : s < 2 ^ 256) :
    solcReadBytes cd.toList s n = Call.bytesAt cd s n := by
  rw [solcReadBytes, wm, Nat.mod_eq_of_lt hs]
  simp only [rb_list, Call.bytesAt, toList_getD]

theorem bytesAt_length (cd : ByteArray) (s n : ℕ) : (Call.bytesAt cd s n).length = n := by
  simp [Call.bytesAt]

theorem word_eq (cd : ByteArray) (s : ℕ) :
    (bytesToWord (Call.bytesAt cd s 32)).toNat = Call.wordAt cd s := by
  have h := toNat_lt (Call.bytesAt cd s 32)
  rw [bytesAt_length] at h
  rw [bytesToWord, Call.wordAt]
  have e : Ethereum.fromByteArrayBigEndian ⟨(Call.bytesAt cd s 32).toArray⟩ = toNat (Call.bytesAt cd s 32) := by
    have hb := bs_toList (Call.bytesAt cd s 32)
    simp only [bs] at hb
    simp only [Ethereum.fromByteArrayBigEndian, hb, fromBE_eq]
  show (Ethereum.UInt256.ofNat _).toNat = _
  rw [e, Ethereum.UInt256.toNat_ofNat_of_lt (by rw [Ethereum.UInt256.size]; simpa using h)]

theorem readNat_eq (cd : ByteArray) (s : ℕ) (hs : s < 2 ^ 256) :
    solcReadNat cd.toList s = Call.wordAt cd s := by
  rw [solcReadNat, readBytes_eq cd s 32 hs, word_eq]

theorem bytesAt_add (cd : ByteArray) (s a b : ℕ) :
    Call.bytesAt cd s (a + b) = Call.bytesAt cd s a ++ Call.bytesAt cd (s + a) b := by
  simp only [Call.bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro k _; simp [Nat.add_assoc]

def w32 : ABIType := .elem (.bytes ⟨31, by decide⟩)

theorem dec_w (cd : ByteArray) (s : ℕ) (hs : s < 2 ^ 256) :
    decodeValue? w32 cd.toList s {} = some (W (Call.bytesAt cd s 32)) := by
  rw [w32, decodeValue?]
  simp only [readBytes_eq cd s 32 hs, decodeABIValue?, readBytes?, zeroPadding?, bytesAt_length,
    List.drop_zero, List.take_of_length_le (le_of_eq (bytesAt_length _ _ _))]
  simp [W, List.take_of_length_le (le_of_eq (bytesAt_length cd s 32))]

theorem dec_b (cd : ByteArray) (t : ℕ) (ht : t < 2 ^ 256) :
    decodeValue? .bytes cd.toList t {} false =
      if solcMaxU64 < Call.wordAt cd t || badExtent true false cd.toList t (Call.wordAt cd t) 1 then none
      else some (B (Call.bytesAt cd (t + 32) (Call.wordAt cd t))) := by
  rw [decodeValue?]
  have hm : isMemory ({} : CalldataPlan) = true := by decide
  simp only [hm, readNat_eq cd t ht]
  split
  · rfl
  rw [readBytes_eq cd t _ ht, bytesAt_add]
  simp only [decodeABIValue?, readNat?, readWord?, readBytes?, List.drop_zero, List.drop_left' (bytesAt_length _ _ _),
    List.take_left' (bytesAt_length _ _ _), bytesAt_length]
  have hw : (↑(bytesToWord (Call.bytesAt cd t 32)).val : ℕ) = Call.wordAt cd t := word_eq cd t
  rename_i hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
  simp [hw, solcMaxLen, hc.1, B, bs, List.take_of_length_le (le_of_eq (bytesAt_length _ _ _)), bytesAt_length]

theorem len_toList (cd : ByteArray) : cd.toList.length = cd.size := by
  rw [EVM.byteArray_toList_eq_data, Array.length_toList]; rfl

/-- The store `verify`'s arguments decode to. -/
def store (cd : ByteArray) : Stele.Store :=
  let off := Call.wordAt cd 132
  ((((((∅ : Stele.Store).insert "P" (W (Call.bytesAt cd 4 32))).insert "root" (W (Call.bytesAt cd 36 32))).insert
    "m0" (W (Call.bytesAt cd 68 32))).insert "m1" (W (Call.bytesAt cd 100 32))).insert "sig"
    (B (Call.bytesAt cd (off + 36) (Call.wordAt cd (off + 4)))))

theorem decode_raw (cd : ByteArray) :
    ABI.decodeCalldataWithMode (.solc08Calldata []) ["P", "root", "m0", "m1", "sig"] [w32, w32, w32, w32, .bytes] cd =
      let off := Call.wordAt cd 132
      let len := Call.wordAt cd (off + 4)
      if 4 ≤ cd.size ∧ solcSLT (solcSub cd.size 4) 160 = false ∧ ¬ solcMaxU64 < off ∧
        (solcMaxU64 < len || badExtent true false cd.toList (off + 4) len 1) = false then some (store cd)
      else none := by
  rw [ABI.decodeCalldataWithMode, decodeCalldata, len_toList, ite_self]
  have hh : abiTupleHeadSize? [w32, w32, w32, w32, .bytes] = some 160 := by
    simp [abiTupleHeadSize?, w32, isDynamicABIType, staticABIEncodedSize?]
  have he : [w32, w32, w32, w32, ABIType.bytes].isEmpty = false := rfl
  have hs : stride? w32 = some 32 := by simp [stride?, w32, isDynamicABIType, staticABIEncodedSize?]
  have hd : isDynamicABIType w32 = false := rfl
  have hdb : isDynamicABIType .bytes = true := rfl
  have hsb : stride? .bytes = some 32 := rfl
  have hr : ∀ v, retainFailure ({} : CalldataPlan) v = v := fun v ↦ by
    unfold retainFailure; simp
  have ha : ∀ a b, a + b < 2 ^ 256 → solcAdd a b = a + b := fun a b h ↦ by rw [solcAdd, wm, Nat.mod_eq_of_lt h]
  have hoff : solcReadNat cd.toList 132 = Call.wordAt cd 132 := readNat_eq cd 132 (by norm_num)
  simp only [decodeArgs?, hh, he, List.find?_nil, Option.map_none, Option.getD_none, Bool.false_eq_true,
    ite_false, Option.bind_eq_bind, Option.bind_some]
  simp only [decodeFields?, hs, hd, hr, List.headD_nil, Option.bind_eq_bind, List.tail_nil, Option.bind_some, Bool.false_eq_true, ite_false,
    Bool.and_false, Bool.not_true, ha 4 0 (by norm_num), ha 4 32 (by norm_num), ha 4 64 (by norm_num),
    ha 4 96 (by norm_num), ha 4 128 (by norm_num), Nat.zero_add, Nat.reduceAdd,
    dec_w cd 4 (by norm_num), dec_w cd 36 (by norm_num), dec_w cd 68 (by norm_num), dec_w cd 100 (by norm_num),
    hsb, hdb, ite_true, solcTailTarget?, hoff]
  by_cases h4 : cd.size < 4
  · simp [h4]
  by_cases hS : solcSLT (solcSub cd.size 4) 160 = true
  · simp [h4, hS]
  by_cases hO : solcMaxU64 < Call.wordAt cd 132
  · simp [h4, hS, hO]
  have hO' : Call.wordAt cd 132 < 2 ^ 64 := by unfold solcMaxU64 at hO; omega
  simp only [h4, hS, hO, ite_false, Option.bind_some, Bool.false_eq_true]
  rw [ha 4 _ (by omega), dec_b cd _ (by omega), Nat.add_comm 4]
  split
  · rename_i hc; simp [hc]
  · rename_i hc
    simp only [Option.bind_some, Bool.not_eq_true] at hc ⊢
    simp only [hc, and_true, Nat.not_lt.mp h4, not_false_eq_true, ite_true]
    simp only [decodeCalldata.insertValues, store, Nat.add_assoc]

theorem signed_ofNat (a : ℕ) (ha : a < 2 ^ 256) :
    EVM.signed (EVM.Word.ofNat a) = if a < 2 ^ 255 then (a : ℤ) else (a : ℤ) - 2 ^ 256 := by
  have h := Reasoning.Theory.ulit_toNat' a ha
  unfold EVM.signed EVM.Word.ofNat
  simp only [Ethereum.UInt256.toNat] at h
  simp only [h, EVM.signBit, EVM.twoPow, EVM.wordModulus]
  split <;> simp

theorem slt_eq (a b : ℕ) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    solcSLT a b = decide ((if a < 2 ^ 255 then (a : ℤ) else (a : ℤ) - 2 ^ 256) <
      (if b < 2 ^ 255 then (b : ℤ) else (b : ℤ) - 2 ^ 256)) := by
  rw [solcSLT, signed_ofNat a ha, signed_ofNat b hb]

theorem sub_eq (a b : ℕ) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    solcSub a b = if b ≤ a then a - b else 2 ^ 256 + a - b := by
  have ha' := Reasoning.Theory.ulit_toNat' a ha
  have hb' := Reasoning.Theory.ulit_toNat' b hb
  unfold solcSub EVM.Word.ofNat
  show (Ethereum.UInt256.sub _ _).toNat = _
  split
  · rw [Reasoning.Theory.usub_toNat (by omega), ha', hb']
  · rw [Reasoning.Theory.usub_toNat_underflow (by omega), ha', hb']; rfl

theorem cond_iff (l : List UInt8) (n off len : ℕ) (hn : n < 2 ^ 256) (hl : l.length = n) :
    (4 ≤ n ∧ solcSLT (solcSub n 4) 160 = false ∧ ¬ solcMaxU64 < off ∧
      (decide (solcMaxU64 < len) || badExtent true false l (off + 4) len 1) = false) ↔
    (164 ≤ n ∧ n < 2 ^ 255 ∧ off < 2 ^ 64 ∧ off + 35 < n ∧ len < 2 ^ 64 ∧ off + len + 36 ≤ n) := by
  have hM : solcMaxU64 = 2 ^ 64 - 1 := rfl
  by_cases h4 : 4 ≤ n
  swap
  · simp only [h4, false_and, false_iff]; omega
  by_cases hO : off < 2 ^ 64
  swap
  · simp only [hM]; omega
  by_cases hL : len < 2 ^ 64
  swap
  · have hT : decide (solcMaxU64 < len) = true := by simp [hM]; omega
    simp only [hT, Bool.true_or]; simp; omega
  have hd : decide (solcMaxU64 < len) = false := by simp [hM]; omega
  have hsub : solcSub n 4 = n - 4 := by rw [sub_eq n 4 hn (by norm_num), ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
  have a1 : solcAdd (off + 4) 31 = off + 35 := by rw [solcAdd, wm, Nat.mod_eq_of_lt (by omega)]
  have a2 : solcAdd (solcAdd (off + 4) 32) (len * 1) = off + len + 36 := by
    rw [solcAdd, solcAdd, wm, Nat.mod_eq_of_lt (a := off + 4 + 32) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  simp only [hd, Bool.false_or, badExtent, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    ite_false, a1, a2, hsub, hl, wm, Nat.mod_eq_of_lt hn, slt_eq _ _ (show n - 4 < 2 ^ 256 by omega) (by norm_num : 160 < 2 ^ 256),
    slt_eq _ _ (show off + 35 < 2 ^ 256 by omega) hn]
  split_ifs <;> simp <;> omega

/-- The conditions under which the calldata of `verify` decodes. -/
def decodes (cd : ByteArray) : Prop :=
  164 ≤ cd.size ∧ cd.size < 2 ^ 255 ∧ Call.wordAt cd 132 < 2 ^ 64 ∧ Call.wordAt cd 132 + 35 < cd.size ∧
    Call.wordAt cd (Call.wordAt cd 132 + 4) < 2 ^ 64 ∧
    Call.wordAt cd 132 + Call.wordAt cd (Call.wordAt cd 132 + 4) + 36 ≤ cd.size

instance (cd : ByteArray) : Decidable (decodes cd) := by unfold decodes; infer_instance

theorem decode_eq (cd : ByteArray) (hn : cd.size < 2 ^ 256) :
    cfg.externalABI.decodeCalldata? (vT.params.map Param.name) (transitionSignature vT).paramTypes cd =
      if decodes cd then some (store cd) else none := by
  rw [show cfg.externalABI.decodeCalldata? = ABI.decodeCalldataWithMode (.solc08Calldata []) from rfl,
    show vT.params.map Param.name = ["P", "root", "m0", "m1", "sig"] from rfl,
    show (transitionSignature vT).paramTypes = [w32, w32, w32, w32, .bytes] from rfl, decode_raw cd]
  simp only [cond_iff cd.toList cd.size _ _ hn (len_toList cd), decodes]

theorem store_P (cd : ByteArray) : (store cd)["P"]? = some (W (Call.bytesAt cd 4 32)) := by
  simp only [store, Std.HashMap.getElem?_insert]; simp
theorem store_root (cd : ByteArray) : (store cd)["root"]? = some (W (Call.bytesAt cd 36 32)) := by
  simp only [store, Std.HashMap.getElem?_insert]; simp
theorem store_m0 (cd : ByteArray) : (store cd)["m0"]? = some (W (Call.bytesAt cd 68 32)) := by
  simp only [store, Std.HashMap.getElem?_insert]; simp
theorem store_m1 (cd : ByteArray) : (store cd)["m1"]? = some (W (Call.bytesAt cd 100 32)) := by
  simp only [store, Std.HashMap.getElem?_insert]; simp
theorem store_sig (cd : ByteArray) : (store cd)["sig"]? =
    some (B (Call.bytesAt cd (Call.wordAt cd 132 + 36) (Call.wordAt cd (Call.wordAt cd 132 + 4)))) := by
  simp [store]

end LeanSphincs.SteleProof
