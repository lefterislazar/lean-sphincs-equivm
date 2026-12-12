import LeanSphincs.RuntimeBlocks_005
import LeanSphincs.RuntimeBlocks_006
import LeanSphincs.TraceChain
import LeanSphincs.Swar
import LeanSphincs.ModelFacts

/-!
# LeanSphincs: `wots`, the run of the code

`wots(M, p, base)` (pcs 6641 to 9089) hashes the digits, checks their sum, and calls `chain` 40
times; between two calls a block stores the end of the chain before at `0x8a + 20 (i - 1)` and the
next chain's index at `0x25` (`wmem`). `wpc i` is the block the `i`-th call returns to.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

open leanSphincsBlocks leanSphincs leanSphincs.Spec

/-- The block that chain call `i - 1` returns to, for `i` from 1 to 40. -/
def wpc (i : ℕ) : ℕ := [0, 6840, 6896, 6952, 7008, 7064, 7120, 7176, 7233, 7290, 7347, 7404, 7461, 7518, 7576, 7634, 7692, 7750, 7808, 7866, 7924, 7982, 8040, 8098, 8156, 8214, 8272, 8330, 8388, 8446, 8504, 8562, 8620, 8678, 8736, 8794, 8852, 8910, 8968, 9026, 9077].getD i 0

/-- The memory after the block between chain calls `i - 1` and `i`: the end of chain `i - 1`, then the
index `i` at `0x25`. -/
def wmem (i : ℕ) (m : ByteArray) (v : UInt256) : ByteArray :=
  (UInt256.ofNat (i * 2 ^ 248)).toByteArray.write 0
    (v.toByteArray.write 0 m (UInt256.ofNat (118 + 20 * i)).toNat 32) (UInt256.ofNat 37).toNat 32

set_option maxHeartbeats 4000000 in
/-- The blocks between chain calls `i - 1` and `i`, for `i` from 1 to 38. -/
theorem wots_block {ee : ExecutionEnv} {g : Sat256} {s0 : State} {m : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {v p c dg : UInt256} {R : List UInt256}
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 38) (hR : R.length + 8 ≤ 1024)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (wpc i)) (v :: p :: c :: dg :: R) m aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 885)
      (UInt256.shiftLeft dg (UInt256.ofNat (4 * i)) ::
        uInt256OfByteArray (ee.calldata.readBytes (p + UInt256.ofNat (4 + 20 * i)).toNat 32) ::
        UInt256.ofNat (wpc (i + 1)) :: p :: c :: dg :: R) (wmem i m v) aw rdata σ k C := by
  interval_cases i
  · exact leanSphincs_block_6840_packed (by omega) h
  · exact leanSphincs_block_6896_packed (by omega) h
  · exact leanSphincs_block_6952_packed (by omega) h
  · exact leanSphincs_block_7008_packed (by omega) h
  · exact leanSphincs_block_7064_packed (by omega) h
  · exact leanSphincs_block_7120_packed (by omega) h
  · exact leanSphincs_block_7176_packed (by omega) h
  · exact leanSphincs_block_7233_packed (by omega) h
  · exact leanSphincs_block_7290_packed (by omega) h
  · exact leanSphincs_block_7347_packed (by omega) h
  · exact leanSphincs_block_7404_packed (by omega) h
  · exact leanSphincs_block_7461_packed (by omega) h
  · exact leanSphincs_block_7518_packed (by omega) h
  · exact leanSphincs_block_7576_packed (by omega) h
  · exact leanSphincs_block_7634_packed (by omega) h
  · exact leanSphincs_block_7692_packed (by omega) h
  · exact leanSphincs_block_7750_packed (by omega) h
  · exact leanSphincs_block_7808_packed (by omega) h
  · exact leanSphincs_block_7866_packed (by omega) h
  · exact leanSphincs_block_7924_packed (by omega) h
  · exact leanSphincs_block_7982_packed (by omega) h
  · exact leanSphincs_block_8040_packed (by omega) h
  · exact leanSphincs_block_8098_packed (by omega) h
  · exact leanSphincs_block_8156_packed (by omega) h
  · exact leanSphincs_block_8214_packed (by omega) h
  · exact leanSphincs_block_8272_packed (by omega) h
  · exact leanSphincs_block_8330_packed (by omega) h
  · exact leanSphincs_block_8388_packed (by omega) h
  · exact leanSphincs_block_8446_packed (by omega) h
  · exact leanSphincs_block_8504_packed (by omega) h
  · exact leanSphincs_block_8562_packed (by omega) h
  · exact leanSphincs_block_8620_packed (by omega) h
  · exact leanSphincs_block_8678_packed (by omega) h
  · exact leanSphincs_block_8736_packed (by omega) h
  · exact leanSphincs_block_8794_packed (by omega) h
  · exact leanSphincs_block_8852_packed (by omega) h
  · exact leanSphincs_block_8910_packed (by omega) h
  · exact leanSphincs_block_8968_packed (by omega) h

/-- The last of them, before chain call 39: the arguments are taken off the stack. -/
theorem wots_block39 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {m : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {v p dg : UInt256} {R : List UInt256}
    (hR : R.length + 8 ≤ 1024)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 9026) (v :: p :: UInt256.ofNat 784 :: dg :: R) m aw
      rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 885)
      (UInt256.shiftLeft dg (UInt256.ofNat (4 * 39)) ::
        uInt256OfByteArray (ee.calldata.readBytes (p + UInt256.ofNat (4 + 20 * 39)).toNat 32) :: R)
      (wmem 39 m v) aw rdata σ k C :=
  leanSphincs_block_9026_packed (by omega) h

/-! ### What `wots` computes -/

private theorem tn_aux (n : ℕ) : (UInt256.ofNat n).toNat = n % 2 ^ 256 := rfl
/-- A literal word's number. -/
theorem tn (n : ℕ) : (UInt256.ofNat n).toNat = n % 2 ^ 256 := tn_aux n

theorem memHas_wword_frame {m : ByteArray} {a : ℕ} {L : List UInt8} (h : memHas m a L) (w : UInt256) (d : ℕ)
    (hd : a + L.length ≤ d ∨ d + 32 ≤ a) : memHas (w.toByteArray.write 0 m d 32) a L :=
  memHas_congr (fun i h1 h2 => mb_wword_out w m d i (by omega)) h

theorem memHas_write_frame {m src : ByteArray} {a : ℕ} {L : List UInt8} (h : memHas m a L) (so d len : ℕ)
    (hsrc : so + len ≤ src.size) (hd : a + L.length ≤ d ∨ d + len ≤ a) :
    memHas (src.write so m d len) a L :=
  memHas_congr (fun i h1 h2 => by rw [mb_write _ _ _ _ _ _ hsrc, if_neg (by omega)]) h

theorem memHas_write {m src : ByteArray} {s : ℕ} {L : List UInt8} (h : memHas src s L) (d len : ℕ)
    (hl : len ≤ L.length) (hsrc : s + len ≤ src.size) : memHas (src.write s m d len) d (L.take len) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [mb_write _ _ _ _ _ _ hsrc, if_pos (by omega), Nat.add_sub_cancel_left, h i (by omega),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

/-- Digit `i` of a word, after a shift left by `4 i`. -/
theorem shl_digit (x : UInt256) (i : ℕ) (hi : i < 40) :
    chainDigit (UInt256.shiftLeft x (UInt256.ofNat (4 * i))) = x.toNat / 2 ^ (252 - 4 * i) % 16 := by
  unfold chainDigit
  rw [shiftLeft_toNat _ _ (by omega)]
  have h1 : (2 : ℕ) ^ 256 = 2 ^ (256 - 4 * i) * 2 ^ (4 * i) := by rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℕ) ^ 252 = 2 ^ (252 - 4 * i) * 2 ^ (4 * i) := by rw [← pow_add]; congr 1; omega
  have h3 : (2 : ℕ) ^ (256 - 4 * i) = 2 ^ (252 - 4 * i) * 16 := by
    rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add]; congr 1; omega
  rw [h1, Nat.mul_mod_mul_right, h2, Nat.mul_div_mul_right _ _ (by positivity), h3,
    Nat.mod_mul_right_div_self]

theorem chainDigit_eq (x : UInt256) : chainDigit x = x.toNat / 2 ^ (252 - 4 * 0) % 16 := by
  unfold chainDigit
  rw [Nat.mod_eq_of_lt]
  have := toNat_lt_256pow x
  rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at this ⊢; omega

theorem sub375_eq (w : UInt256) : UInt256.sub w (UInt256.ofNat 375) = UInt256.ofNat 0 ↔ w.toNat = 375 := by
  constructor
  · intro h
    have := congrArg (fun u : UInt256 => u.val) h
    simp only [UInt256.sub] at this
    have h' : w.val = (UInt256.ofNat 375).val := sub_eq_zero.mp (by rw [this]; rfl)
    have := congrArg Fin.val h'
    exact this.trans rfl
  · intro h
    have hw : w = UInt256.ofNat 375 := by
      apply u256_inj; rw [h]; rfl
    subst hw
    show (⟨_ - _⟩ : UInt256) = _
    rw [sub_self]; rfl


theorem div_pow256 (i a b : ℕ) : i * 256 ^ (a + b) / 256 ^ a = i * 256 ^ b := by
  rw [pow_add, Nat.mul_comm (256 ^ a), ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]

theorem idx_byte (i j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 31) : i * 256 ^ 31 / 256 ^ (31 - j) % 256 = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, j = e + 1 := ⟨j - 1, by omega⟩
  have h31 : (256 : ℕ) ^ 31 = 256 ^ (31 - (e + 1)) * 256 ^ e * 256 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [h31, show i * (256 ^ (31 - (e + 1)) * 256 ^ e * 256) = 256 ^ (31 - (e + 1)) * (i * 256 ^ e * 256) by ring,
    Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_left]

/-- A word with `i` in its top byte, stored at `d`, puts `i, 0, 0, 0` at `d`. -/
theorem memHas_idx (i : ℕ) (hi : i < 256) (m : ByteArray) (d : ℕ) :
    memHas ((UInt256.ofNat (i * 2 ^ 248)).toByteArray.write 0 m d 32) d [UInt8.ofNat i, 0, 0, 0] := by
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  rw [mb_wword, if_pos (by omega), Nat.add_sub_cancel_left,
    wbyte_ofNat _ _ (by calc i * 2 ^ 248 < 256 * 2 ^ 248 := by omega
                          _ ≤ 2 ^ 256 := by norm_num),
    show (2 : ℕ) ^ 248 = 256 ^ 31 by norm_num]
  interval_cases j
  · rw [Nat.sub_zero, Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt hi]; rfl
  all_goals rw [idx_byte _ _ (by omega) (by omega)]; rfl

set_option maxRecDepth 2000000 in
theorem wpc_valid (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 40) :
    (D_J leanSphincsBytecode 0).contains (UInt256.ofNat (wpc i)) = true := by
  interval_cases i <;> exact leanSphincsJumpdest rfl rfl

theorem thP_length (P a x : Bytes) : (Pure.thP P a x).length = 20 := by
  rw [thP_eq, List.length_take, EVM.byteArray_toList_eq_data, Array.length_toList, ByteArray.size_data,
    Reasoning.Theory.keccak_size]; rfl

theorem chainP_length (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (hv : value.length = 20)
    (start stop : ℕ) : (Pure.chainP P layer tree leaf i value start stop).length = 20 := by
  unfold Pure.chainP
  generalize List.range' start (stop - start) = js
  induction js generalizing value with
  | nil => exact hv
  | cons j js ih => exact ih _ (thP_length _ _ _)

section Wots

variable (P : Bytes) (layer tree leaf : ℕ) (sig : Bytes) (h : ℕ)

/-- Digit `i` of the digest number `h`. -/
def wdig (i : ℕ) : ℕ := h / 2 ^ (252 - 4 * i) % 16

/-- The start of chain `i` in the one-time signature. -/
def wchunk (i : ℕ) : Bytes := (sig.drop (4 + 20 * i)).take 20

/-- The end of chain `i`. -/
def wend (i : ℕ) : Bytes := Pure.chainP P layer tree leaf i (wchunk sig i) (wdig h i) 15

/-- The ends of the first `n` chains. -/
def wflat (n : ℕ) : Bytes := ((List.range n).map (wend P layer tree leaf sig h)).flatten

theorem wflat_succ (n : ℕ) : wflat P layer tree leaf sig h (n + 1) =
    wflat P layer tree leaf sig h n ++ wend P layer tree leaf sig h n := by
  simp [wflat, List.range_succ]

theorem wchunk_length (hs : sig.length = 804) (i : ℕ) (hi : i < 40) : (wchunk sig i).length = 20 := by
  simp [wchunk, hs]; omega

theorem wflat_length (hs : sig.length = 804) : ∀ n ≤ 40, (wflat P layer tree leaf sig h n).length = 20 * n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [wflat_succ, List.length_append, wflat_length hs n (by omega), wend,
      chainP_length _ _ _ _ _ _ (wchunk_length sig hs n (by omega))]; ring

/-- The state of `wots` at the block after chain call `i - 1`: `v` carries the end of chain `i - 1`,
memory holds the address up to the chain index at 0 and the ends before at `0x60`. -/
def WJ (m0 m : ByteArray) (v : UInt256) (i : ℕ) : Prop :=
  wrep v (wend P layer tree leaf sig h (i - 1)) ∧ memHas m 0 (pre32 P layer tree CHAIN leaf ++ [0, 0, 0]) ∧
    memHas m 96 (P ++ adrs layer tree 1 leaf ++ wflat P layer tree leaf sig h (i - 1)) ∧
    ∀ j, 950 ≤ j → mb m j = mb m0 j

end Wots

set_option maxHeartbeats 1000000 in
/-- One turn of `wots`: the block after chain call `i - 1` and chain call `i`. -/
theorem wots_step {P : Bytes} {layer tree leaf : ℕ} {sig : Bytes} {h : ℕ}
    {ee : ExecutionEnv} {g : Sat256} {s0 : State} {m0 m : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {v p c K : UInt256} {R : List UInt256}
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 38) (hR : R.length + 16 ≤ 1024)
    (hP : P.length = 20) (hsl : sig.length = 804) (hsig : memHas ee.calldata p.toNat sig)
    (hp : p.toNat + 804 < 2 ^ 256) (hK : K.toNat = h)
    (hJ : WJ P layer tree leaf sig h m0 m v i)
    (hrun : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (wpc i)) (v :: p :: c :: K :: R) m aw rdata σ k C) :
    ∃ v' m' aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (wpc (i + 1))) (v' :: p :: c :: K :: R) m'
      aw rdata σ k C ∧ WJ P layer tree leaf sig h m0 m' v' (i + 1) := by
  obtain ⟨aw1, k1, C1, r1⟩ := wots_block i hi1 hi2 (by omega) hrun
  obtain ⟨hJv, hJ0, hJ96, hJf⟩ := hJ
  have hcd : (p + UInt256.ofNat (4 + 20 * i)).toNat = p.toNat + (4 + 20 * i) := by
    rw [uadd_toNat, tn, Nat.mod_eq_of_lt (show 4 + 20 * i < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt (show p.toNat + (4 + 20 * i) < UInt256.size by unfold UInt256.size; omega)]
  have hv : wrep (uInt256OfByteArray (ee.calldata.readBytes (p + UInt256.ofNat (4 + 20 * i)).toNat 32))
      (wchunk sig i) := by
    rw [hcd]
    exact wrep_cdl (wchunk_length sig hsl i (by omega)) (memHas_take (memHas_drop hsig _ (by omega)) 20)
  have e37 : (UInt256.ofNat 37).toNat = 37 := rfl
  have ew : (UInt256.ofNat (118 + 20 * i)).toNat = 118 + 20 * i := by
    rw [tn, Nat.mod_eq_of_lt (show 118 + 20 * i < 2 ^ 256 by omega)]
  have hpre : (pre32 P layer tree CHAIN leaf ++ [0, 0, 0]).length = 37 := by
    simp [pre32_length P hP]
  have hQ : memHas (wmem i m v) 0 (Qc P layer tree leaf i) := by
    unfold Qc wmem
    rw [e37, ew, memHas_append]
    refine ⟨memHas_wword_frame (memHas_wword_frame hJ0 v _ (by omega)) _ _ (by omega), ?_⟩
    rw [hpre]
    exact memHas_idx i (by omega) _ 37
  obtain ⟨v', m', aw2, k2, C2, r2, hv', hQ', hfr⟩ :=
    chain_spec (by simp; omega) (wpc_valid (i + 1) (by omega) (by omega)) r1 hQ (Qc_length P hP _ _ _ _)
      (fun j hj => Qc_adrs P layer tree leaf i j (by omega) (by omega)) hv
  refine ⟨v', m', aw2, k2, C2, r2, ?_, (memHas_append.mp hQ').1, ?_, ?_⟩
  · rw [shl_digit K i (by omega), hK] at hv'
    simpa only [Nat.add_sub_cancel, wend, wdig] using hv'
  · simp only [Nat.add_sub_cancel]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hJ96 hJv ew ⊢
    have hl : (P ++ adrs layer tree 1 leaf ++ wflat P layer tree leaf sig h i').length = 42 + 20 * i' := by
      rw [List.length_append, List.length_append, hP, adrs_length, wflat_length P layer tree leaf sig h hsl i' (by omega)]
    apply memHas_congr (fun j hj _ => hfr j (by omega))
    rw [wflat_succ, ← List.append_assoc, memHas_append, hl]
    unfold wmem
    rw [e37, ew]
    refine ⟨memHas_wword_frame (memHas_wword_frame hJ96 v _ (by rw [hl]; omega)) _ _ (by omega),
      memHas_wword_frame ?_ _ _ (by omega)⟩
    rw [show 96 + (42 + 20 * i') = 118 + 20 * (i' + 1) by ring]
    exact memHas_wword hJv _ _
  · intro j hj
    rw [hfr j (by omega)]
    unfold wmem
    rw [e37, ew, mb_wword_out _ _ _ _ (by omega), mb_wword_out _ _ _ _ (by omega)]
    exact hJf j hj


/-- The 38 turns of `wots` between chain calls 0 and 39. -/
theorem wots_loop {P : Bytes} {layer tree leaf : ℕ} {sig : Bytes} {h : ℕ}
    {ee : ExecutionEnv} {g : Sat256} {s0 : State} {m0 : ByteArray}
    {rdata : ByteArray} {σ : AccountMap} {p c K : UInt256} {R : List UInt256}
    (hR : R.length + 16 ≤ 1024)
    (hP : P.length = 20) (hsl : sig.length = 804) (hsig : memHas ee.calldata p.toNat sig)
    (hp : p.toNat + 804 < 2 ^ 256) (hK : K.toNat = h) :
    ∀ n ≤ 38, ∀ (m : ByteArray) (v aw : UInt256) (k C : ℕ), WJ P layer tree leaf sig h m0 m v 1 →
      RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (wpc 1)) (v :: p :: c :: K :: R) m aw rdata σ k C →
      ∃ v' m' aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (wpc (1 + n))) (v' :: p :: c :: K :: R) m'
        aw rdata σ k C ∧ WJ P layer tree leaf sig h m0 m' v' (1 + n)
  | 0, _, m, v, aw, k, C, hJ, hrun => ⟨v, m, aw, k, C, hrun, hJ⟩
  | n + 1, hn, m, v, aw, k, C, hJ, hrun => by
    obtain ⟨v1, m1, aw1, k1, C1, r1, hJ1⟩ := wots_loop hR hP hsl hsig hp hK n (by omega) m v aw k C hJ hrun
    exact wots_step (1 + n) (by omega) (by omega) hR hP hsl hsig hp hK hJ1 r1

/-! ### The model's side, the start and the end -/

theorem zipIdx_map_range {β : Type} (f : ℕ → β) (k : ℕ) :
    ((List.range k).map f).zipIdx = (List.range k).map fun i ↦ (f i, i) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- The digest number of `wots`. -/
def wnum (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) : ℕ :=
  Spec.toNat ((Ethereum.KEC ⟨(P ++ adrs layer tree ENCODING leaf ++ M ++ counter).toArray⟩).toList)

/-- `wotsPkFromSig`, with the digits of the digest number and the ends of `wflat`. -/
theorem wots_model (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) (hsl : sig.length = 804) :
    Pure.wotsPkFromSigP P layer tree leaf M sig =
      let h := wnum P layer tree leaf M (sig.take 4)
      if ((List.range 40).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16).sum ≠ 375 then none
      else some (Pure.thP P (adrs layer tree WOTS_PK leaf) (wflat P layer tree leaf sig h 40)) := by
  unfold Pure.wotsPkFromSigP Pure.digitsP
  simp only [wnum]
  congr 3
  rw [show Spec.N = 19 + 1 from rfl, Chunks.chunks_eq 19 40 _ (by simp [hsl]), zipIdx_map_range, List.map_map]
  unfold wflat
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp, wend, wchunk, wdig, List.drop_drop]
  congr 1
  simp [List.getD_eq_getElem?_getD, hi, show V = 40 from rfl]
  rw [show 256 - 4 * (i + 1) = 252 - 4 * i by omega]


/-- `KECCAK256` of memory that holds `L`, as the model's number of the digest. -/
theorem kec_toNat {m : ByteArray} {a n : UInt256} {L : List UInt8} (h : memHas m a.toNat L)
    (hn : n.toNat = L.length) :
    (keccakWord a n m).toNat = Spec.toNat ((Ethereum.KEC ⟨L.toArray⟩).toList) := by
  have hl : (Ethereum.KEC ⟨L.toArray⟩).toList.length = 32 := by
    rw [EVM.byteArray_toList_eq_data, Array.length_toList, ByteArray.size_data, Reasoning.Theory.keccak_size]
  have := toNat_div_eq (keccakWord a n m) (Ethereum.KEC ⟨L.toArray⟩).toList 32 le_rfl (by omega)
    (fun j hj => by
      rw [wbyte_keccakWord _ _ _ _ hj, hn, readWithPadding_of_memHas h, mb_eq_getD])
  rwa [Nat.sub_self, pow_zero, Nat.div_one, List.take_of_length_le (by omega)] at this

theorem adrs_mid (P : Bytes) (layer tree ty leaf : ℕ) (hty : ty < 256) :
    P.drop 10 ++ adrs layer tree ty leaf =
      (P.drop 10 ++ be 1 layer ++ be 8 tree) ++ [UInt8.ofNat ty] ++ (be 4 leaf ++ be 4 0 ++ be 4 0) := by
  simp [adrs, be1 ty hty]

theorem adrs_mid_len (P : Bytes) (hP : P.length = 20) (layer tree : ℕ) :
    (P.drop 10 ++ be 1 layer ++ be 8 tree).length = 19 := by simp [hP, be_length]

theorem wb32_type {base : UInt256} {P : Bytes} {layer tree leaf : ℕ} (hP : P.length = 20)
    (hb : wb32 base (P.drop 10 ++ adrs layer tree CHAIN leaf)) (ty : ℕ) (hty : ty < 256) :
    wb32 (UInt256.lor base (UInt256.ofNat (ty * 2 ^ 96))) (P.drop 10 ++ adrs layer tree ty leaf) := by
  rw [adrs_mid P _ _ _ _ (by norm_num [CHAIN])] at hb
  rw [adrs_mid P _ _ _ _ hty]
  exact wb32_lor (adrs_mid_len P hP layer tree) hb ty hty

/-- `P` and an address, the first 10 bytes of `P` at 0 and the rest as a word at 10. -/
theorem memHas_P_adrs {m : ByteArray} {a : ℕ} {P L : Bytes} (hP : P.length = 20)
    (h0 : memHas m a (P.take 10)) (h8 : memHas m (a + 10) (P.drop 10 ++ L)) : memHas m a (P ++ L) := by
  rw [← List.take_append_drop 10 P, List.append_assoc, memHas_append]
  refine ⟨h0, ?_⟩
  rwa [List.length_take, Nat.min_eq_left (by omega)]

set_option maxHeartbeats 1000000 in
/-- What the check block of `wots` hashes for the digits. -/
theorem wots_digits_mem {m cd : ByteArray} {base Mw p : UInt256} {P Mb sig : Bytes} {layer tree leaf : ℕ}
    (hP : P.length = 20) (hsl : sig.length = 804) (hsig : memHas cd p.toNat sig) (hpsz : p.toNat + 804 ≤ cd.size)
    (hm0 : memHas m 0 (P.take 10)) (hbase : wb32 base (P.drop 10 ++ adrs layer tree CHAIN leaf)) (hM : wrep Mw Mb) :
    memHas (cd.write p.toNat (Mw.toByteArray.write 0
      ((UInt256.lor base (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 m (UInt256.ofNat 10).toNat 32)
      (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat) 0
      (P ++ adrs layer tree ENCODING leaf ++ Mb ++ sig.take 4) := by
  have hw7 : wb32 (UInt256.lor base (UInt256.ofNat 554597137599850363154807652352))
      (P.drop 10 ++ adrs layer tree ENCODING leaf) := wb32_type hP hbase 7 (by norm_num)
  have hpl : (P ++ adrs layer tree ENCODING leaf).length = 42 := by simp [hP, adrs_length]
  simp only [show (UInt256.ofNat 10).toNat = 10 from rfl, show (UInt256.ofNat 42).toNat = 42 from rfl,
    show (UInt256.ofNat 62).toNat = 62 from rfl, show (UInt256.ofNat 4).toNat = 4 from rfl]
  rw [memHas_append, memHas_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine memHas_write_frame (memHas_wword_frame ?_ _ _ (by left; omega)) _ _ _ (by omega) (by left; omega)
    exact memHas_P_adrs hP (memHas_wword_frame hm0 _ _ (by left; simp [hP])) (memHas_wb32 hw7 _ _)
  · rw [hpl]
    exact memHas_write_frame (memHas_wword hM _ _) _ _ _ (by omega) (by left; rw [wrep_len hM])
  · rw [List.length_append, hpl, wrep_len hM]
    exact memHas_write hsig _ _ (by omega) (by omega)


set_option maxHeartbeats 1000000 in
/-- The memory `wots` hands to chain 0: the address of chain 0 at 0, `P` and the address of the
public key at `0x60`. -/
theorem wots_chain0_mem {mC : ByteArray} {base : UInt256} {P : Bytes} {layer tree leaf : ℕ}
    (hP : P.length = 20) (h0 : memHas mC 0 (P.take 10)) (h96 : memHas mC 96 (P.take 10))
    (hbase : wb32 base (P.drop 10 ++ adrs layer tree CHAIN leaf)) :
    let mF := (⟨0⟩ : UInt256).toByteArray.write 0 (base.toByteArray.write 0
      ((UInt256.lor base (UInt256.ofNat 79228162514264337593543950336)).toByteArray.write 0 mC
        (UInt256.ofNat 106).toNat 32) (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 37).toNat 32
    memHas mF 0 (Qc P layer tree leaf 0) ∧ memHas mF 96 (P ++ adrs layer tree WOTS_PK leaf) ∧
      ∀ j, 138 ≤ j → mb mF j = mb mC j := by
  intro mF
  have hw1 : wb32 (UInt256.lor base (UInt256.ofNat 79228162514264337593543950336))
      (P.drop 10 ++ adrs layer tree WOTS_PK leaf) := wb32_type hP hbase 1 (by norm_num)
  have e0 : (⟨0⟩ : UInt256) = UInt256.ofNat (0 * 2 ^ 248) := rfl
  simp only [mF, e0, show (UInt256.ofNat 10).toNat = 10 from rfl, show (UInt256.ofNat 106).toNat = 106 from rfl,
    show (UInt256.ofNat 37).toNat = 37 from rfl]
  refine ⟨?_, ?_, ?_⟩
  · have hE : memHas (base.toByteArray.write 0 ((UInt256.lor base (UInt256.ofNat 79228162514264337593543950336)).toByteArray.write 0 mC 106 32) 10 32) 0
        (P ++ adrs layer tree CHAIN leaf) :=
      memHas_P_adrs hP (memHas_wword_frame (memHas_wword_frame h0 _ _ (by left; simp [hP])) _ _ (by left; simp [hP]))
        (memHas_wb32 hbase _ _)
    rw [adrs_pre] at hE
    have hE37 := memHas_take hE 37
    have ht : (pre32 P layer tree CHAIN leaf ++ [0, 0, 0, 0, 0, 0, 0, 0]).take 37 =
        pre32 P layer tree CHAIN leaf ++ [0, 0, 0] := by
      rw [List.take_append, List.take_of_length_le (by simp [pre32_length P hP]), pre32_length P hP]; rfl
    rw [ht] at hE37
    unfold Qc
    rw [memHas_append]
    refine ⟨memHas_wword_frame hE37 _ _ (by left; simp [pre32_length P hP]), ?_⟩
    rw [show (pre32 P layer tree CHAIN leaf ++ ([0, 0, 0] : List UInt8)).length = 37 by simp [pre32_length P hP]]
    exact memHas_idx 0 (by norm_num) _ 37
  · refine memHas_wword_frame (memHas_wword_frame (memHas_P_adrs hP ?_ ?_) _ _ (by right; omega)) _ _ (by right; omega)
    · exact memHas_wword_frame h96 _ _ (by left; simp [hP])
    · exact memHas_wb32 hw1 _ _
  · intro j hj
    rw [mb_wword_out _ _ _ _ (by omega), mb_wword_out _ _ _ _ (by omega), mb_wword_out _ _ _ _ (by omega)]

/-- What pc 9090 returns: the word `false`. -/
theorem output_false (mem : ByteArray) :
    ((⟨0⟩ : UInt256).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat
      (UInt256.ofNat 32).toNat = Call.output false := by
  apply byteArray_ext_mb (by rw [readWithPadding_size]; rfl)
  intro j hj
  rw [readWithPadding_size, show (UInt256.ofNat 32).toNat = 32 from rfl] at hj
  rw [mb_readWithPadding, show (UInt256.ofNat 32).toNat = 32 from rfl, if_pos hj, show (⟨0⟩ : UInt256).toNat = 0 from rfl, Nat.zero_add, mb_wword, if_pos (by omega),
    Nat.sub_zero, show (⟨0⟩ : UInt256) = UInt256.ofNat 0 from rfl, wbyte_ofNat _ _ (by norm_num), Nat.zero_div, Nat.zero_mod]
  unfold Call.output
  simp only [mb, Bool.false_eq_true, if_false]
  interval_cases j <;> rfl


theorem wmem_Qc {P : Bytes} {layer tree leaf : ℕ} {m : ByteArray} {v : UInt256} (hP : P.length = 20)
    (i : ℕ) (hi : i ≤ 39) (h0 : memHas m 0 (pre32 P layer tree CHAIN leaf ++ [0, 0, 0])) :
    memHas (wmem i m v) 0 (Qc P layer tree leaf i) := by
  have ew : (UInt256.ofNat (118 + 20 * i)).toNat = 118 + 20 * i := by
    rw [tn, Nat.mod_eq_of_lt (show 118 + 20 * i < 2 ^ 256 by omega)]
  unfold Qc wmem
  rw [show (UInt256.ofNat 37).toNat = 37 from rfl, ew, memHas_append]
  refine ⟨memHas_wword_frame (memHas_wword_frame h0 v _ (by left; simp [pre32_length P hP]; omega)) _ _
    (by left; simp [pre32_length P hP]), ?_⟩
  rw [show (pre32 P layer tree CHAIN leaf ++ ([0, 0, 0] : List UInt8)).length = 37 by simp [pre32_length P hP]]
  exact memHas_idx i (by omega) _ 37

theorem wmem_buf {P : Bytes} {layer tree leaf : ℕ} {sig : Bytes} {h : ℕ} {m : ByteArray} {v : UInt256}
    (hP : P.length = 20) (hsl : sig.length = 804) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ 39)
    (h96 : memHas m 96 (P ++ adrs layer tree 1 leaf ++ wflat P layer tree leaf sig h (i - 1)))
    (hv : wrep v (wend P layer tree leaf sig h (i - 1))) :
    memHas (wmem i m v) 96 (P ++ adrs layer tree 1 leaf ++ wflat P layer tree leaf sig h i) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h96 hv
  have ew : (UInt256.ofNat (118 + 20 * (i' + 1))).toNat = 118 + 20 * (i' + 1) := by
    rw [tn, Nat.mod_eq_of_lt (show 118 + 20 * (i' + 1) < 2 ^ 256 by omega)]
  have hl : (P ++ adrs layer tree 1 leaf ++ wflat P layer tree leaf sig h i').length = 42 + 20 * i' := by
    rw [List.length_append, List.length_append, hP, adrs_length, wflat_length P layer tree leaf sig h hsl i' (by omega)]
  rw [wflat_succ, ← List.append_assoc, memHas_append, hl]
  unfold wmem
  rw [show (UInt256.ofNat 37).toNat = 37 from rfl, ew]
  refine ⟨memHas_wword_frame (memHas_wword_frame h96 v _ (by rw [hl]; omega)) _ _ (by omega),
    memHas_wword_frame ?_ _ _ (by omega)⟩
  rw [show 96 + (42 + 20 * i') = 118 + 20 * (i' + 1) by ring]
  exact memHas_wword hv _ _

theorem wmem_out (i : ℕ) (hi : i ≤ 39) (m : ByteArray) (v : UInt256) (j : ℕ) (hj : 950 ≤ j) :
    mb (wmem i m v) j = mb m j := by
  have ew : (UInt256.ofNat (118 + 20 * i)).toNat = 118 + 20 * i := by
    rw [tn, Nat.mod_eq_of_lt (show 118 + 20 * i < 2 ^ 256 by omega)]
  unfold wmem
  rw [show (UInt256.ofNat 37).toNat = 37 from rfl, ew, mb_wword_out _ _ _ _ (by omega),
    mb_wword_out _ _ _ _ (by omega)]


open leanSphincsBlocks in
set_option maxHeartbeats 4000000 in
/-- **`wots`**: from pc 6641 with `M, p, base, ret`, the run returns `false` when the digits do not
sum to 375, and otherwise returns to `ret` with the one-time public key, as `wotsPkFromSig` says. -/
theorem wots_spec {P Mb sig : Bytes} {layer tree leaf : ℕ} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {m : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {Mw p base ret : UInt256}
    {R : List UInt256}
    (hR : R.length + 32 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true)
    (hP : P.length = 20) (hsl : sig.length = 804) (hsig : memHas ee.calldata p.toNat sig)
    (hpsz : p.toNat + 804 ≤ ee.calldata.size) (hcds : ee.calldata.size < 2 ^ 256)
    (hm0 : memHas m 0 (P.take 10)) (hm96 : memHas m 96 (P.take 10))
    (hbase : wb32 base (P.drop 10 ++ adrs layer tree CHAIN leaf)) (hM : wrep Mw Mb)
    (hrun : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (Mw :: p :: base :: ret :: R) m aw rdata σ k C) :
    (Pure.wotsPkFromSigP P layer tree leaf Mb sig = none ∧ RDret fork leanSphincsBytecode g s0 σ (Call.output false)) ∨
    ∃ pk, Pure.wotsPkFromSigP P layer tree leaf Mb sig = some pk ∧
      ∃ w m' aw k C, RD fork leanSphincsBytecode ee g s0 ret (w :: R) m' aw rdata σ k C ∧ wrep w pk ∧
        memHas m' 0 (P.take 10) ∧ memHas m' 96 (P.take 10) ∧ ∀ j, 950 ≤ j → mb m' j = mb m j := by
  have hD := wots_digits_mem hP hsl hsig hpsz hm0 hbase hM
  generalize hmC : ee.calldata.write p.toNat (Mw.toByteArray.write 0
      ((UInt256.lor base (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 m (UInt256.ofNat 10).toNat 32)
      (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat = mC at hD
  have hK := kec_toNat (a := ⟨0⟩) (n := UInt256.ofNat 66) hD
    (by simp [hP, adrs_length, wrep_len hM, hsl]; rfl)
  generalize hKdef : keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) mC = K at hK
  have hKn : K.toNat = wnum P layer tree leaf Mb (sig.take 4) := hK
  have hsw := Swar.swarWord_toNat K
  rw [hKn] at hsw
  have hmCo : ∀ j, 74 ≤ j → mb mC j = mb m j := by
    intro j hj
    rw [← hmC, mb_write _ _ _ _ _ _ (by simp only [show (UInt256.ofNat 4).toNat = 4 from rfl]; omega),
      if_neg (by simp only [show (UInt256.ofNat 4).toNat = 4 from rfl, show (UInt256.ofNat 62).toNat = 62 from rfl]; omega),
      show (UInt256.ofNat 42).toNat = 42 from rfl, show (UInt256.ofNat 10).toNat = 10 from rfl,
      mb_wword_out _ _ _ _ (by omega), mb_wword_out _ _ _ _ (by omega)]
  rw [wots_model P layer tree leaf Mb sig hsl]
  simp only []
  split_ifs with hs
  · refine .inl ⟨rfl, ?_⟩
    have hc : UInt256.sub (Swar.swarWord K) (UInt256.ofNat 375) ≠ UInt256.ofNat 0 := fun h0 =>
      hs (hsw ▸ (sub375_eq _).mp h0)
    subst hKdef hmC
    obtain ⟨_, _, _, r1⟩ := leanSphincs_block_6641_taken_packed (by simp; omega) hc hrun
    have r2 := leanSphincs_block_9090 (by simp [leanSphincs_block_6641_taken_stack]; omega) r1
    rwa [output_false] at r2
  · refine .inr ⟨_, rfl, ?_⟩
    have hc : UInt256.sub (Swar.swarWord K) (UInt256.ofNat 375) = UInt256.ofNat 0 :=
      (sub375_eq _).mpr (hsw.trans (not_not.mp hs))
    have h0C : memHas mC 0 (P.take 10) := by
      have := memHas_take hD 10
      rwa [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega)] at this
    have h96C : memHas mC 96 (P.take 10) := memHas_congr (fun j hj _ => hmCo j (by omega)) hm96
    obtain ⟨hQ0, hB0, hF0⟩ := wots_chain0_mem (layer := layer) (tree := tree) (leaf := leaf) hP h0C h96C hbase
    subst hKdef hmC
    obtain ⟨_, _, _, r1⟩ := leanSphincs_block_6641_fallthrough_packed (by simp; omega) hc hrun
    obtain ⟨_, _, _, r2⟩ := leanSphincs_block_6816_packed (by simp [leanSphincs_block_6641_fallthrough_stack]; omega) r1
    have hcd4 : (p + UInt256.ofNat 4).toNat = p.toNat + (4 + 20 * 0) := by
      rw [uadd_toNat, show (UInt256.ofNat 4).toNat = 4 from rfl, Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]
    have hv0 : wrep (uInt256OfByteArray (ee.calldata.readBytes (p + UInt256.ofNat 4).toNat 32)) (wchunk sig 0) := by
      rw [hcd4]
      exact wrep_cdl (wchunk_length sig hsl 0 (by omega)) (memHas_take (memHas_drop hsig _ (by omega)) 20)
    obtain ⟨v1, m1, aw1, k1, C1, r3, hv1, hQ1, hF1⟩ :=
      chain_spec (by simp; omega) (leanSphincsJumpdest rfl rfl) r2 hQ0 (Qc_length P hP _ _ _ _)
        (fun j hj => Qc_adrs P layer tree leaf 0 j (by omega) (by omega)) hv0
    -- the state after chain call 0
    have hJ1 : WJ P layer tree leaf sig (wnum P layer tree leaf Mb (sig.take 4)) m m1 v1 1 := by
      refine ⟨?_, (memHas_append.mp hQ1).1, ?_, ?_⟩
      · rw [chainDigit_eq, hKn] at hv1; exact hv1
      · simp only [Nat.sub_self, wflat, List.range_zero, List.map_nil, List.flatten_nil, List.append_nil]
        exact memHas_congr (fun j hj _ => hF1 j (by omega)) hB0
      · intro j hj
        rw [hF1 j (by omega)]; exact (hF0 j (by omega)).trans (hmCo j (by omega))
    obtain ⟨v39, m39, aw39, k39, C39, r39, hJ39⟩ :=
      wots_loop (by simp; omega) hP hsl hsig (by omega) hKn 38 le_rfl m1 v1 aw1 k1 C1 hJ1 r3
    obtain ⟨hJv, hJ0, hJ96, hJf⟩ := hJ39
    obtain ⟨_, _, _, r40⟩ := wots_block39 (by simp; omega) r39
    have hcd : (p + UInt256.ofNat (4 + 20 * 39)).toNat = p.toNat + (4 + 20 * 39) := by
      rw [uadd_toNat, tn, Nat.mod_eq_of_lt (show 4 + 20 * 39 < 2 ^ 256 by omega),
        Nat.mod_eq_of_lt (show p.toNat + (4 + 20 * 39) < UInt256.size by unfold UInt256.size; omega)]
    have hv39 : wrep (uInt256OfByteArray (ee.calldata.readBytes (p + UInt256.ofNat (4 + 20 * 39)).toNat 32))
        (wchunk sig 39) := by
      rw [hcd]
      exact wrep_cdl (wchunk_length sig hsl 39 (by omega)) (memHas_take (memHas_drop hsig _ (by omega)) 20)
    obtain ⟨v', m', aw', k', C', r37, hv', hQ', hF'⟩ :=
      chain_spec (by simp; omega) (leanSphincsJumpdest rfl rfl) r40 (wmem_Qc hP 39 (by omega) hJ0)
        (Qc_length P hP _ _ _ _) (fun j hj => Qc_adrs P layer tree leaf 39 j (by omega) (by omega)) hv39
    obtain ⟨_, _, _, r38⟩ := leanSphincs_block_9077_packed (by simp; omega) hret r37
    -- the last end and the hash of the buffer
    have hbuf39 := wmem_buf (v := v39) hP hsl 39 (by omega) (by omega) hJ96 hJv
    rw [shl_digit _ 39 (by omega), hKn] at hv'
    have hl : (P ++ adrs layer tree 1 leaf ++ wflat P layer tree leaf sig (wnum P layer tree leaf Mb (sig.take 4)) 39).length
        = 822 := by
      rw [List.length_append, List.length_append, hP, adrs_length, wflat_length _ _ _ _ _ _ hsl 39 (by omega)]
    have hfin : memHas (v'.toByteArray.write 0 m' (UInt256.ofNat 918).toNat 32) 96
        (P ++ adrs layer tree 1 leaf ++ wflat P layer tree leaf sig (wnum P layer tree leaf Mb (sig.take 4)) 40) := by
      rw [show (UInt256.ofNat 918).toNat = 918 from rfl, wflat_succ, ← List.append_assoc, memHas_append, hl]
      refine ⟨memHas_wword_frame (memHas_congr (fun j hj _ => hF' j (by omega)) hbuf39) _ _ (by rw [hl]; omega),
        memHas_wword (show wrep v' (wend P layer tree leaf sig _ 39) from hv') _ _⟩
    have hw := kec_wrep (a := UInt256.ofNat 96) (n := UInt256.ofNat 842) hfin
      (by rw [List.length_append, wflat_length _ _ _ _ _ _ hsl 40 le_rfl, List.length_append, hP, adrs_length]; rfl)
    refine ⟨_, _, _, _, _, r38, ?_, ?_, ?_, ?_⟩
    · rw [thP_eq]; exact hw
    · have := memHas_take hQ' 10
      rw [show (Qc P layer tree leaf 39).take 10 = P.take 10 by
        simp [Qc, pre32, List.take_append_of_le_length, hP]] at this
      exact memHas_wword_frame this _ _ (by left; simp only [List.length_take, hP, show (UInt256.ofNat 918).toNat = 918 from rfl]; omega)
    · have := memHas_take hfin 10
      rwa [List.append_assoc, List.take_append_of_le_length (by omega)] at this
    · intro j hj
      show mb (v'.toByteArray.write 0 m' (UInt256.ofNat 918).toNat 32) j = _
      rw [mb_wword_out _ _ _ _ (by simp only [show (UInt256.ofNat 918).toNat = 918 from rfl]; omega),
        hF' j (by omega), wmem_out 39 (by omega) _ _ j hj, hJf j hj]

end LeanSphincs
