import Ethereum.Crypto.Keccak256
import EVM.Lemmas
import LeanSphincs.Call

/-!
# LeanSphincs: the model's Keccak-256 is the EVM's

The model computes Keccak-256 with its own sponge and its own Keccak-f[1600]
(`formal/Scheme/Keccak.lean`); the EVM's `KECCAK256` is evmlean's `Ethereum.KEC`
(`Ethereum/Crypto/Keccak256.lean`). The two are different Lean programs for the same function,
and the proof needs them equal on every input: this is its one obligation that is not about the
contract.

evmlean proves its kernel-friendly `hash` equal to a `referenceHash` on `Vector UInt64 25`
(`hash_eq_referenceHash`), the state type of the model, which is the side compared with:

* the permutations agree (`keccakF_eq_permute`): a round of the model is written lane by lane
  (`round_chi`, `linear_eq`, `thetaV_lane`) and mapped to evmlean's `Lanes.round`
  (`ofState_round`), whose fold is evmlean's `ofState_permute`;
* the sponges agree block by block (`absorbBlock_eq`, `absorbP_eq`), with the padding byte by
  byte (`padBlock_getD`), and so do the digests (`digest_eq`).

evmlean's sponge helpers are private: `blockAt'` … `encodeDigest'` are public copies, identified
with them by `rfl` (`referenceHash_eq`). The `#guard`s check the statements on inputs around the
136-byte block boundary.
-/

open OracleComp OracleSpec
open Ethereum.Crypto.Keccak256

namespace LeanSphincs.KB
open leanSphincs Keccak

theorem pi_fold (g : ℕ → UInt64) :
    (List.range 25).foldl (fun b i ↦ b.setIfInBounds (keccakPi i) (g i)) (Vector.replicate 25 0) =
      #v[g 0, g 6, g 12, g 18, g 24, g 3, g 9, g 10, g 16, g 22, g 1, g 7, g 13, g 19, g 20,
        g 4, g 5, g 11, g 17, g 23, g 2, g 8, g 14, g 15, g 21] := by
  simp only [List.range_eq_range', List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil, Nat.reduceAdd]
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_setIfInBounds, keccakPi, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul]
  interval_cases i <;> simp

def chiIota (b : Vector UInt64 25) (rc : UInt64) : Vector UInt64 25 :=
  let chi := fun (x y z : UInt64) => x ^^^ (~~~ y &&& z)
  #v[chi b[0] b[1] b[2] ^^^ rc, chi b[1] b[2] b[3], chi b[2] b[3] b[4], chi b[3] b[4] b[0], chi b[4] b[0] b[1],
   chi b[5] b[6] b[7], chi b[6] b[7] b[8], chi b[7] b[8] b[9], chi b[8] b[9] b[5], chi b[9] b[5] b[6],
   chi b[10] b[11] b[12], chi b[11] b[12] b[13], chi b[12] b[13] b[14], chi b[13] b[14] b[10], chi b[14] b[10] b[11],
   chi b[15] b[16] b[17], chi b[16] b[17] b[18], chi b[17] b[18] b[19], chi b[18] b[19] b[15], chi b[19] b[15] b[16],
   chi b[20] b[21] b[22], chi b[21] b[22] b[23], chi b[22] b[23] b[24], chi b[23] b[24] b[20], chi b[24] b[20] b[21]]

theorem lane_lt (a : Vector UInt64 25) (i : ℕ) (h : i < 25) : lane a i = a[i] := by
  simp [lane, Array.getD_eq_getD_getElem?, h]

theorem round_chi (a : Vector UInt64 25) (rc : UInt64) : Keccak.round a rc = chiIota (linear a) rc := by
  simp only [Keccak.round, chiIota]
  generalize linear a = b
  apply Vector.ext; intro i hi
  interval_cases i <;> simp [lane_lt]

def colV (a : Vector UInt64 25) : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)

def thetaV (a : Vector UInt64 25) : Vector UInt64 25 := Vector.ofFn fun i ↦
    lane a i ^^^ (colV a).toArray.getD ((i.val + 4) % 5) 0 ^^^ rot ((colV a).toArray.getD ((i.val + 1) % 5) 0) 1

theorem linear_eq (a : Vector UInt64 25) : linear a =
    let g := fun i => rot (lane (thetaV a) i) (keccakRho.getD i 0)
    #v[g 0, g 6, g 12, g 18, g 24, g 3, g 9, g 10, g 16, g 22, g 1, g 7, g 13, g 19, g 20,
        g 4, g 5, g 11, g 17, g 23, g 2, g 8, g 14, g 15, g 21] := by
  unfold linear thetaV colV; exact pi_fold _

theorem getD_ofFn {n : ℕ} (f : Fin n → UInt64) (i : ℕ) :
    (Vector.ofFn f).toArray.getD i 0 = if h : i < n then f ⟨i, h⟩ else 0 := by
  by_cases h : i < n <;> simp [Array.getD_eq_getD_getElem?, h]

theorem thetaV_lane (a : Vector UInt64 25) (i : ℕ) (h : i < 25) : lane (thetaV a) i =
    let c := fun x => lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
    lane a i ^^^ (c ((i + 4) % 5) ^^^ rot (c ((i + 1) % 5)) 1) := by
  have h1 : (i + 4) % 5 < 5 := Nat.mod_lt _ (by omega)
  have h2 : (i + 1) % 5 < 5 := Nat.mod_lt _ (by omega)
  conv_lhs => unfold lane
  simp only [thetaV, colV, getD_ofFn, h, h1, h2, dite_eq_left_iff, dite_true, UInt64.xor_assoc]

theorem toNat_rot (w : UInt64) (n : ℕ) (h0 : 0 < n) (h : n < 64) :
    (rot w n).toNat = Nat.lor (Nat.shiftLeft w.toNat n % 2 ^ 64) (Nat.shiftRight w.toNat (64 - n)) := by
  have h1 : (UInt64.ofNat n).toNat % 64 = n := by rw [UInt64.toNat_ofNat']; omega
  have h2 : (UInt64.ofNat (64 - n)).toNat % 64 = 64 - n := by rw [UInt64.toNat_ofNat']; omega
  simp only [rot, show n ≠ 0 by omega, ↓reduceIte]
  change (w <<< UInt64.ofNat n ||| w >>> UInt64.ofNat (64 - n)).toNat = _
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, h1, h2]
  rfl

theorem rot_zero (w : UInt64) : rot w 0 = w := rfl

theorem toNat_complement (w : UInt64) : (~~~w).toNat = (2 ^ 64 - 1) ^^^ w.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_not, show UInt64.size - 1 - w.toNat = 2 ^ 64 - (w.toNat + 1) by
      simp only [UInt64.size]; omega,
    Nat.testBit_two_pow_sub_succ w.toNat_lt, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 64
  · simp [hi]
  · simp [hi, Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]

set_option maxHeartbeats 1000000 in
theorem ofState_round (a : Vector UInt64 25) (rc : UInt64) :
    Lanes.ofState (Keccak.round a rc) = (Lanes.ofState a).round rc.toNat := by
  rw [round_chi, linear_eq]
  simp only [chiIota, Lanes.ofState, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero]
  simp (disch := decide) only [thetaV_lane]
  simp only [keccakRho, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.reduceMod]
  simp (disch := decide) only [lane_lt]
  simp (disch := decide) only [UInt64.toNat_xor, UInt64.toNat_and, toNat_complement, toNat_rot, rot_zero]
  rfl

theorem lanes_permute (a : Lanes) :
    a.permute = keccakRC.foldl (fun a rc => a.round rc.toNat) a := rfl

theorem ofState_keccakF (s : Vector UInt64 25) :
    Lanes.ofState (keccakF1600 s) = (Lanes.ofState s).permute := by
  rw [lanes_permute, keccakF1600]
  generalize keccakRC = l
  induction l generalizing s with
  | nil => rfl
  | cons rc l ih => simp only [List.foldl_cons, ih, ofState_round]

theorem ofState_inj {s t : Vector UInt64 25} (h : Lanes.ofState s = Lanes.ofState t) : s = t := by
  simp only [Lanes.ofState, Lanes.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩ := h
  apply Vector.ext; intro i hi
  interval_cases i <;> apply UInt64.toNat_inj.mp <;> assumption

theorem keccakF_eq_permute (s : Vector UInt64 25) : keccakF1600 s = permute s :=
  ofState_inj (by rw [ofState_keccakF, ofState_permute])

/-! Public copies of evmlean's private sponge. -/
def blockAt' (input : ByteArray) (offset : Nat) : Block :=
  Vector.ofFn fun i => input[offset + i]!

def finalBlock' (input : ByteArray) (offset : Nat) : Block :=
  let remaining := input.size - offset
  Vector.ofFn fun i =>
    if i < remaining then
      input[offset + i]!
    else if i = remaining then
      if i = Ethereum.Crypto.Keccak256.rateBytes - 1 then 0x81 else 0x01
    else if i = Ethereum.Crypto.Keccak256.rateBytes - 1 then
      0x80
    else
      0

def decodeLane' (block : Block) (i : Nat) : UInt64 := Id.run do
  let mut result : UInt64 := 0
  for j in [0:8] do
    result := result |||
      block[Fin.ofNat 136 (8 * i + j)].toUInt64.shiftLeft (8 * j).toUInt64
  return result

def absorbBlock' (state : State) (block : Block) : State :=
  let mixed := Id.run do
    let mut result := state
    for i in [0:17] do
      let index := Fin.ofNat 25 i
      result := result.set index.val (result[index] ^^^ decodeLane' block i) index.isLt
    return result
  permute mixed

def absorb' (input : ByteArray) : State := Id.run do
  let fullBlocks := input.size / Ethereum.Crypto.Keccak256.rateBytes
  let mut state : State := Vector.replicate 25 0
  for i in [0:fullBlocks] do
    state := absorbBlock' state (blockAt' input (i * Ethereum.Crypto.Keccak256.rateBytes))
  state := absorbBlock' state (finalBlock' input (fullBlocks * Ethereum.Crypto.Keccak256.rateBytes))
  return state

def encodeDigest' (state : State) : ByteArray :=
  ByteArray.mk <| Array.ofFn fun i : Fin Ethereum.Crypto.Keccak256.digestBytes =>
    let laneNumber := i.val / 8
    let byteNumber := i.val % 8
    (state[Fin.ofNat 25 laneNumber].shiftRight (8 * byteNumber).toUInt64).toUInt8

set_option maxRecDepth 100000 in
theorem referenceHash_eq (input : ByteArray) : referenceHash input = encodeDigest' (absorb' input) := rfl

theorem decodeLane_eq (b : List UInt8) (B : Block) (i : ℕ) (hi : i < 17)
    (hB : ∀ t (ht : t < 136), B[t] = b.getD t 0) : littleEndianLane b i = decodeLane' B i := by
  have hidx : ∀ t, t < 8 → (8 * i + t) % 136 = 8 * i + t := fun t ht => Nat.mod_eq_of_lt (by omega)
  simp only [littleEndianLane, decodeLane', Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl, pure_bind, List.range'_succ, List.range'_zero,
    List.foldl_cons, List.foldl_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv,
    Fin.getElem_fin, Fin.val_ofNat, hidx, Nat.reduceLT, List.range_eq_range']
  rw [hB _ (by omega), hB _ (by omega), hB _ (by omega), hB _ (by omega), hB _ (by omega),
    hB _ (by omega), hB _ (by omega), hB _ (by omega)]
  rfl

def mixP (st : State) (b : List UInt8) : State :=
  Vector.ofFn fun i ↦ if i.val < 17 then lane st i ^^^ littleEndianLane b i else lane st i

set_option maxHeartbeats 2000000 in
theorem absorbBlock_eq (st : State) (b : List UInt8) (B : Block)
    (hB : ∀ t (ht : t < 136), B[t] = b.getD t 0) :
    keccakF1600 (mixP st b) = absorbBlock' st B := by
  rw [keccakF_eq_permute, absorbBlock']
  refine congrArg permute ?_
  have hd : ∀ i, i < 17 → littleEndianLane b i = decodeLane' B i := fun i hi => decodeLane_eq b B i hi hB
  apply Vector.ext; intro i hi
  simp only [mixP, Vector.getElem_ofFn, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl, pure_bind, List.range'_succ, List.range'_zero,
    List.foldl_cons, List.foldl_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Fin.getElem_fin,
    Fin.val_ofNat, Nat.reduceMod]
  interval_cases i <;> simp [Vector.getElem_set, lane_lt, hd]

def absorbP : ℕ → State → List UInt8 → State
  | 0, st, d => keccakF1600 (mixP st (padBlock padFirst d))
  | k + 1, st, d => absorbP k (keccakF1600 (mixP st (d.take rate))) (d.drop rate)

theorem getElem!_bs (data : List UInt8) (p : ℕ) :
    (⟨data.toArray⟩ : ByteArray)[p]! = data.getD p 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : p < data.length
  · rw [getElem!_pos (⟨data.toArray⟩ : ByteArray) p (by simpa [ByteArray.size] using h),
      List.getElem?_eq_getElem h]
    rfl
  · rw [getElem!_neg (⟨data.toArray⟩ : ByteArray) p (by simpa [ByteArray.size] using h),
      List.getElem?_eq_none (by omega)]
    rfl

theorem getD_modify (l : List UInt8) (f : UInt8 → UInt8) (n t : ℕ) (h : n < l.length) :
    (l.modify n f).getD t 0 = if t = n then f (l.getD t 0) else l.getD t 0 := by
  by_cases ht : t = n
  · subst ht; simp [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_modify, Ne.symm ht, ht]

theorem padBlock_getD (r : List UInt8) (hr : r.length < 136) (t : ℕ) (ht : t < 136) :
    (padBlock padFirst r).getD t 0 =
      if t < r.length then r.getD t 0
      else if t = r.length then (if t = 135 then 0x81 else 0x01)
      else if t = 135 then 0x80 else 0 := by
  have hl : (r ++ List.replicate (rate - r.length) 0).length = 136 := by simp [rate]; omega
  unfold padBlock
  rw [getD_modify _ _ _ _ (by rw [List.length_modify, hl]; decide),
    getD_modify _ _ _ _ (by rw [hl]; omega)]
  have happ : ∀ u, (r ++ List.replicate (rate - r.length) 0).getD u 0 = if u < r.length then r.getD u 0 else 0 := by
    intro u
    by_cases hu : u < r.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hu, hu]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : r.length ≤ u),
        List.getElem?_replicate, hu, if_false]
      split_ifs <;> rfl
  simp only [happ, show rate - 1 = 135 from rfl, padFirst, padLast]
  split_ifs <;> first | omega | rfl | decide | simp

theorem absorbP_eq (data : List UInt8) (k j : ℕ) (st : State) (hk : k + j = data.length / 136) :
    absorbP k st (data.drop (136 * j)) =
      absorbBlock' ((List.range' j k).foldl
          (fun s i => absorbBlock' s (blockAt' ⟨data.toArray⟩ (i * Ethereum.Crypto.Keccak256.rateBytes))) st)
        (finalBlock' ⟨data.toArray⟩ (data.length / 136 * Ethereum.Crypto.Keccak256.rateBytes)) := by
  induction k generalizing j st with
  | zero =>
    have hj : data.length / 136 = j := by omega
    rw [hj]
    simp only [absorbP, List.range'_zero, List.foldl_nil]
    apply absorbBlock_eq
    intro t ht
    have hsz : (⟨data.toArray⟩ : ByteArray).size = data.length := by simp [ByteArray.size]
    have hr : (data.drop (136 * j)).length = data.length - 136 * j := List.length_drop
    rw [padBlock_getD _ (by rw [hr]; omega) t ht]
    simp only [finalBlock', Vector.getElem_ofFn, hsz, getElem!_bs, Ethereum.Crypto.Keccak256.rateBytes, hr,
      List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.mul_comm j 136, Nat.reduceSub]
    rfl
  | succ k ih =>
    rw [absorbP, List.range'_succ, List.foldl_cons, List.drop_drop,
      show 136 * j + rate = 136 * (j + 1) by simp [rate]; ring,
      absorbBlock_eq st _ (blockAt' ⟨data.toArray⟩ (j * Ethereum.Crypto.Keccak256.rateBytes))]
    · exact ih (j + 1) _ (by omega)
    · intro t ht
      simp only [blockAt', Vector.getElem_ofFn, getElem!_bs, Ethereum.Crypto.Keccak256.rateBytes,
        List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show t < rate from ht, if_true]
      rw [show j * 136 + t = 136 * j + t by ring]

theorem absorbWith_id (k : ℕ) (st : State) (d : List UInt8) :
    absorbWith (m := Id) (fun s ↦ pure (keccakF1600 s)) padFirst k st d = pure (absorbP k st d) := by
  induction k generalizing st d with
  | zero => rfl
  | succ k ih => exact ih _ _

theorem absorb'_eq (data : List UInt8) :
    absorb' ⟨data.toArray⟩ = absorbP (data.length / 136) (Vector.replicate 25 0) data := by
  have h := absorbP_eq data (data.length / 136) 0 (Vector.replicate 25 0) (by omega)
  simp only [Nat.mul_zero, List.drop_zero] at h
  rw [h, absorb']
  have hsz : (⟨data.toArray⟩ : ByteArray).size = data.length := by simp [ByteArray.size]
  simp only [Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, hsz,
    Ethereum.Crypto.Keccak256.rateBytes]

theorem digest_eq (st : State) :
    Keccak.digestBytes #v[lane st 0, lane st 1, lane st 2, lane st 3] = (encodeDigest' st).toList := by
  simp only [Keccak.digestBytes, encodeDigest', wordBytes, lane_lt _ _ (by decide : 0 < 25),
    lane_lt _ _ (by decide : 1 < 25), lane_lt _ _ (by decide : 2 < 25), lane_lt _ _ (by decide : 3 < 25)]
  rw [EVM.byteArray_toList_eq_data]
  simp only [Array.toList_ofFn, List.ofFn_succ, List.ofFn_zero, Fin.val_succ, Fin.val_zero,
    Ethereum.Crypto.Keccak256.digestBytes, wordBytes, List.range_eq_range', List.range'_succ,
    List.range'_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, List.flatMap_cons, List.flatMap_nil, Vector.toList_mk,
    List.append_nil]
  rfl

theorem keccak256_eq (data : List UInt8) :
    Keccak.keccak256 data = #v[lane (absorbP (data.length / 136) (Vector.replicate 25 0) data) 0,
      lane (absorbP (data.length / 136) (Vector.replicate 25 0) data) 1,
      lane (absorbP (data.length / 136) (Vector.replicate 25 0) data) 2,
      lane (absorbP (data.length / 136) (Vector.replicate 25 0) data) 3] := by
  simp only [Keccak.keccak256, keccak256With, absorbWith_id, rate]
  rfl

theorem run_bind {α β : Type} (x : Spec.Perm α) (f : α → Spec.Perm β) :
    Tests.Spec.run (x >>= f) = Tests.Spec.run (f (Tests.Spec.run x)) := by
  simp only [Tests.Spec.run, simulateQ_bind]; rfl

theorem run_pure {α : Type} (a : α) : Tests.Spec.run (pure a : Spec.Perm α) = a := by
  simp [Tests.Spec.run, simulateQ_pure]

theorem run_map {α β : Type} (x : Spec.Perm α) (f : α → β) : Tests.Spec.run (f <$> x) = f (Tests.Spec.run x) := by
  simp only [Tests.Spec.run, simulateQ_map]; rfl

theorem run_query (s : Model.KeccakState) : Tests.Spec.run (Model.queryPermutation s) = keccakF1600 s := by
  simp [Tests.Spec.run, Model.queryPermutation, Tests.Spec.keccakF]
  rfl

theorem run_absorbWith (k : ℕ) (st : State) (d : List UInt8) :
    Tests.Spec.run (absorbWith Model.queryPermutation padFirst k st d) = absorbP k st d := by
  induction k generalizing st d with
  | zero => exact run_query _
  | succ k ih =>
    simp only [absorbWith]
    rw [run_bind, ih]
    show absorbP k (Tests.Spec.run (Model.queryPermutation _)) _ = _
    rw [run_query]; rfl

end LeanSphincs.KB

namespace LeanSphincs

open leanSphincs

/-- The model's Keccak-256 over Keccak-f[1600] is evmlean's. -/
theorem digestBytes_keccak256 (data : List UInt8) :
    Keccak.digestBytes (Keccak.keccak256 data) = (Ethereum.KEC ⟨data.toArray⟩).toList := by
  rw [KB.keccak256_eq, KB.digest_eq, Ethereum.KEC, Ethereum.Crypto.Keccak256.hash_eq_referenceHash,
    KB.referenceHash_eq, KB.absorb'_eq]

/-- The scheme's hash, run over Keccak-f[1600], is evmlean's: the form the traces use. -/
theorem run_keccak256 (data : Spec.Bytes) :
    Tests.Spec.run (Spec.keccak256 data) = (Ethereum.KEC ⟨data.toArray⟩).toList := by
  rw [← digestBytes_keccak256, Spec.keccak256, KB.run_map, KB.keccak256_eq]
  simp only [Keccak.keccak256With, Keccak.rate]
  rw [KB.run_bind, KB.run_absorbWith, KB.run_pure]

/-- The bytes `0, 1, …, n - 1`, modulo `256`. -/
private def ramp (n : ℕ) : List UInt8 := (List.range n).map Nat.toUInt8

#guard [0, 1, 3, 62, 82, 104, 120, 135, 136, 137, 271, 272, 273, 382, 400].all fun n ↦
  Keccak.digestBytes (Keccak.keccak256 (ramp n)) = (Ethereum.KEC ⟨(ramp n).toArray⟩).toList ∧
  Tests.Spec.run (Spec.keccak256 (ramp n)) = (Ethereum.KEC ⟨(ramp n).toArray⟩).toList

end LeanSphincs
