import LeanSphincs.RuntimeBlocks_002
import LeanSphincs.RuntimeBlocks_003
import LeanSphincs.RuntimeBlocks_004
import LeanSphincs.BytecodeFacts
import LeanSphincs.Common
import LeanSphincs.HashMem

/-!
# LeanSphincs: `chain`, the run of the code

`chain(d, v)` (pcs 885 to 6640) is a tree of comparisons of `d` with the multiples of `2^252`
and 16 leaves; the leaf of digit `x` runs the steps `x, …, 14` and returns. `chain_run` composes
the summaries of each path: the run returns to the caller with `crun`, the steps written as
functions, which the summaries' terms are by definition.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

open leanSphincsBlocks

/-- The memory after one chain step at position `j`: `j` at `0x27`, the value at `0x28`. -/
def cmem (j : ℕ) (m : ByteArray) (v : UInt256) : ByteArray :=
  v.toByteArray.write 0 ((UInt256.ofNat (j * 2 ^ 248)).toByteArray.write 0 m (UInt256.ofNat 39).toNat 32)
    (UInt256.ofNat 40).toNat 32

/-- The value after one chain step: the hash of the `0x3a` bytes from 0. -/
def cval (j : ℕ) (m : ByteArray) (v : UInt256) : UInt256 :=
  keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) (cmem j m v)

/-- Chain steps at the positions `js`: the memory and the value. -/
def crun : List ℕ → ByteArray → UInt256 → ByteArray × UInt256
  | [], m, v => (m, v)
  | j :: js, m, v => crun js (cmem j m v) (cval j m v)

/-- The digit of `chain`'s first argument: its top 4 bits. -/
def chainDigit (d : UInt256) : ℕ := d.toNat / 2 ^ 252

theorem cmp_lt_t {d : UInt256} {c : ℕ} (h : UInt256.lt d (UInt256.ofNat c) ≠ UInt256.ofNat 0)
    (hc : c < 2 ^ 256) : d.toNat < c := by
  rw [u256_lt_ne_zero, lit_toNat _ hc] at h; exact h

theorem cmp_lt_f {d : UInt256} {c : ℕ} (h : UInt256.lt d (UInt256.ofNat c) = UInt256.ofNat 0)
    (hc : c < 2 ^ 256) : c ≤ d.toNat := by
  have := mt (u256_lt_ne_zero d (UInt256.ofNat c)).mpr (not_not.mpr h)
  rw [lit_toNat _ hc] at this; omega

theorem cmp_gt_t {d : UInt256} {c : ℕ} (h : UInt256.gt (UInt256.ofNat c) d ≠ UInt256.ofNat 0)
    (hc : c < 2 ^ 256) : d.toNat < c := by
  rw [u256_gt_ne_zero, lit_toNat _ hc] at h; exact h

theorem cmp_gt_f {d : UInt256} {c : ℕ} (h : UInt256.gt (UInt256.ofNat c) d = UInt256.ofNat 0)
    (hc : c < 2 ^ 256) : c ≤ d.toNat := by
  have := mt (u256_gt_ne_zero (UInt256.ofNat c) d).mpr (not_not.mpr h)
  rw [lit_toNat _ hc] at this; omega

/-- The stack bound of a summary of `chain`: its stack is that of the call, with at most 3 more. -/
local macro "chain_stk" : tactic => `(tactic| first | omega | (simp only [List.length_cons, leanSphincs_block_1002_stack, leanSphincs_block_1004_stack, leanSphincs_block_1090_stack, leanSphincs_block_1179_fallthrough_stack, leanSphincs_block_1179_taken_stack, leanSphincs_block_1218_stack, leanSphincs_block_1349_stack, leanSphincs_block_1603_fallthrough_stack, leanSphincs_block_1603_taken_stack, leanSphincs_block_1641_stack, leanSphincs_block_1858_stack, leanSphincs_block_2119_fallthrough_stack, leanSphincs_block_2119_taken_stack, leanSphincs_block_2158_stack, leanSphincs_block_2461_stack, leanSphincs_block_2805_stack, leanSphincs_block_2887_stack, leanSphincs_block_3231_stack, leanSphincs_block_3277_fallthrough_stack, leanSphincs_block_3277_taken_stack, leanSphincs_block_3316_stack, leanSphincs_block_3660_stack, leanSphincs_block_3748_stack, leanSphincs_block_4092_stack, leanSphincs_block_4264_fallthrough_stack, leanSphincs_block_4264_taken_stack, leanSphincs_block_4302_stack, leanSphincs_block_4646_stack, leanSphincs_block_4820_stack, leanSphincs_block_5164_stack, leanSphincs_block_5382_fallthrough_stack, leanSphincs_block_5382_taken_stack, leanSphincs_block_5421_stack, leanSphincs_block_5765_stack, leanSphincs_block_6025_stack, leanSphincs_block_6337_stack, leanSphincs_block_964_fallthrough_stack, leanSphincs_block_964_taken_stack] <;> omega))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 4000000 in
/-- **`chain`, the code**: from pc 885 with `d, v, ret` on the stack the run returns to `ret` with
the value of the steps from the digit of `d` to 14 in place of the arguments. -/
theorem chain_run {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {d v ret : UInt256} {R : List UInt256}
    (hR : R.length + 8 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (d :: v :: ret :: R) mem aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 ret
      ((crun (List.range' (chainDigit d) (15 - chainDigit d)) mem v).2 :: R)
      (crun (List.range' (chainDigit d) (15 - chainDigit d)) mem v).1 aw rdata σ k C := by
  have hd : d.toNat < 2 ^ 256 := toNat_lt_256pow d
  rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 79607061350654884353705052193472936649123114457627887777127089005440276627456))) (UInt256.ofNat 0) with c1 | c1
  · have f1 := cmp_lt_f c1 (by norm_num)
    obtain ⟨_, _, _, r1f⟩ := leanSphincs_block_885_fallthrough_packed (by chain_stk) c1 h
    rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 101318078082651670995624611882601919371611236582435493534525386006923988434944))) (UInt256.ofNat 0) with c2 | c2
    · have f2 := cmp_lt_f c2 (by norm_num)
      obtain ⟨_, _, _, r2f⟩ := leanSphincs_block_925_fallthrough_packed (by chain_stk) c2 r1f
      rcases eq_or_ne ((UInt256.gt (UInt256.ofNat 108555083659983933209597798445644913612440610624038028786991485007418559037440) d)) (UInt256.ofNat 0) with c3 | c3
      · have f3 := cmp_gt_f c3 (by norm_num)
        obtain ⟨_, _, _, r3f⟩ := leanSphincs_block_964_fallthrough_packed (by chain_stk) c3 r2f
        obtain ⟨_, _, _, r4⟩ := leanSphincs_block_1002_packed (by chain_stk) hret r3f
        have hx : chainDigit d = 15 := by unfold chainDigit; omega
        rw [hx]
        exact ⟨_, _, _, r4⟩
      · have f3 := cmp_gt_t c3 (by norm_num)
        obtain ⟨_, _, _, r3t⟩ := leanSphincs_block_964_taken_packed (by chain_stk) c3 r2f
        obtain ⟨_, _, _, r5⟩ := leanSphincs_block_1004_packed (by chain_stk) hret r3t
        have hx : chainDigit d = 14 := by unfold chainDigit; omega
        rw [hx]
        exact ⟨_, _, _, r5⟩
    · have f2 := cmp_lt_t c2 (by norm_num)
      obtain ⟨_, _, _, r2t⟩ := leanSphincs_block_925_taken_packed (by chain_stk) c2 r1f
      rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 94081072505319408781651425319558925130781862540832958282059287006429417832448))) (UInt256.ofNat 0) with c6 | c6
      · have f6 := cmp_lt_f c6 (by norm_num)
        obtain ⟨_, _, _, r6f⟩ := leanSphincs_block_1050_fallthrough_packed (by chain_stk) c6 r2t
        obtain ⟨_, _, _, r7⟩ := leanSphincs_block_1090_packed (by chain_stk) hret r6f
        have hx : chainDigit d = 13 := by unfold chainDigit; omega
        rw [hx]
        exact ⟨_, _, _, r7⟩
      · have f6 := cmp_lt_t c6 (by norm_num)
        obtain ⟨_, _, _, r6t⟩ := leanSphincs_block_1050_taken_packed (by chain_stk) c6 r2t
        rcases eq_or_ne ((UInt256.gt (UInt256.ofNat 86844066927987146567678238756515930889952488499230423029593188005934847229952) d)) (UInt256.ofNat 0) with c8 | c8
        · have f8 := cmp_gt_f c8 (by norm_num)
          obtain ⟨_, _, _, r8f⟩ := leanSphincs_block_1179_fallthrough_packed (by chain_stk) c8 r6t
          obtain ⟨_, _, _, r9⟩ := leanSphincs_block_1218_packed (by chain_stk) hret r8f
          have hx : chainDigit d = 12 := by unfold chainDigit; omega
          rw [hx]
          exact ⟨_, _, _, r9⟩
        · have f8 := cmp_gt_t c8 (by norm_num)
          obtain ⟨_, _, _, r8t⟩ := leanSphincs_block_1179_taken_packed (by chain_stk) c8 r6t
          obtain ⟨_, _, _, r10⟩ := leanSphincs_block_1349_packed (by chain_stk) hret r8t
          have hx : chainDigit d = 11 := by unfold chainDigit; omega
          rw [hx]
          exact ⟨_, _, _, r10⟩
  · have f1 := cmp_lt_t c1 (by norm_num)
    obtain ⟨_, _, _, r1t⟩ := leanSphincs_block_885_taken_packed (by chain_stk) c1 h
    rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 50659039041325835497812305941300959685805618291217746767262693003461994217472))) (UInt256.ofNat 0) with c11 | c11
    · have f11 := cmp_lt_f c11 (by norm_num)
      obtain ⟨_, _, _, r11f⟩ := leanSphincs_block_1524_fallthrough_packed (by chain_stk) c11 r1t
      rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 65133050195990359925758679067386948167464366374422817272194891004451135422464))) (UInt256.ofNat 0) with c12 | c12
      · have f12 := cmp_lt_f c12 (by norm_num)
        obtain ⟨_, _, _, r12f⟩ := leanSphincs_block_1564_fallthrough_packed (by chain_stk) c12 r11f
        rcases eq_or_ne ((UInt256.gt (UInt256.ofNat 72370055773322622139731865630429942408293740416025352524660990004945706024960) d)) (UInt256.ofNat 0) with c13 | c13
        · have f13 := cmp_gt_f c13 (by norm_num)
          obtain ⟨_, _, _, r13f⟩ := leanSphincs_block_1603_fallthrough_packed (by chain_stk) c13 r12f
          obtain ⟨_, _, _, r14⟩ := leanSphincs_block_1641_packed (by chain_stk) hret r13f
          have hx : chainDigit d = 10 := by unfold chainDigit; omega
          rw [hx]
          exact ⟨_, _, _, r14⟩
        · have f13 := cmp_gt_t c13 (by norm_num)
          obtain ⟨_, _, _, r13t⟩ := leanSphincs_block_1603_taken_packed (by chain_stk) c13 r12f
          obtain ⟨_, _, _, r15⟩ := leanSphincs_block_1858_packed (by chain_stk) hret r13t
          have hx : chainDigit d = 9 := by unfold chainDigit; omega
          rw [hx]
          exact ⟨_, _, _, r15⟩
      · have f12 := cmp_lt_t c12 (by norm_num)
        obtain ⟨_, _, _, r12t⟩ := leanSphincs_block_1564_taken_packed (by chain_stk) c12 r11f
        rcases eq_or_ne ((UInt256.gt (UInt256.ofNat 57896044618658097711785492504343953926634992332820282019728792003956564819968) d)) (UInt256.ofNat 0) with c16 | c16
        · have f16 := cmp_gt_f c16 (by norm_num)
          obtain ⟨_, _, _, r16f⟩ := leanSphincs_block_2119_fallthrough_packed (by chain_stk) c16 r12t
          obtain ⟨_, _, _, r17⟩ := leanSphincs_block_2158_packed (by chain_stk) hret r16f
          have hx : chainDigit d = 8 := by unfold chainDigit; omega
          rw [hx]
          exact ⟨_, _, _, r17⟩
        · have f16 := cmp_gt_t c16 (by norm_num)
          obtain ⟨_, _, _, r16t⟩ := leanSphincs_block_2119_taken_packed (by chain_stk) c16 r12t
          obtain ⟨_, _, _, r18⟩ := leanSphincs_block_2461_packed (by chain_stk) r16t
          obtain ⟨_, _, _, r19⟩ := leanSphincs_block_2805_packed (by chain_stk) hret r18
          have hx : chainDigit d = 7 := by unfold chainDigit; omega
          rw [hx]
          exact ⟨_, _, _, r19⟩
    · have f11 := cmp_lt_t c11 (by norm_num)
      obtain ⟨_, _, _, r11t⟩ := leanSphincs_block_1524_taken_packed (by chain_stk) c11 r1t
      rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 28948022309329048855892746252171976963317496166410141009864396001978282409984))) (UInt256.ofNat 0) with c20 | c20
      · have f20 := cmp_lt_f c20 (by norm_num)
        obtain ⟨_, _, _, r20f⟩ := leanSphincs_block_2808_fallthrough_packed (by chain_stk) c20 r11t
        rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 43422033463993573283839119378257965444976244249615211514796594002967423614976))) (UInt256.ofNat 0) with c21 | c21
        · have f21 := cmp_lt_f c21 (by norm_num)
          obtain ⟨_, _, _, r21f⟩ := leanSphincs_block_2848_fallthrough_packed (by chain_stk) c21 r20f
          obtain ⟨_, _, _, r22⟩ := leanSphincs_block_2887_packed (by chain_stk) r21f
          obtain ⟨_, _, _, r23⟩ := leanSphincs_block_3231_packed (by chain_stk) hret r22
          have hx : chainDigit d = 6 := by unfold chainDigit; omega
          rw [hx]
          exact ⟨_, _, _, r23⟩
        · have f21 := cmp_lt_t c21 (by norm_num)
          obtain ⟨_, _, _, r21t⟩ := leanSphincs_block_2848_taken_packed (by chain_stk) c21 r20f
          rcases eq_or_ne ((UInt256.gt (UInt256.ofNat 36185027886661311069865932815214971204146870208012676262330495002472853012480) d)) (UInt256.ofNat 0) with c24 | c24
          · have f24 := cmp_gt_f c24 (by norm_num)
            obtain ⟨_, _, _, r24f⟩ := leanSphincs_block_3277_fallthrough_packed (by chain_stk) c24 r21t
            obtain ⟨_, _, _, r25⟩ := leanSphincs_block_3316_packed (by chain_stk) r24f
            obtain ⟨_, _, _, r26⟩ := leanSphincs_block_3660_packed (by chain_stk) hret r25
            have hx : chainDigit d = 5 := by unfold chainDigit; omega
            rw [hx]
            exact ⟨_, _, _, r26⟩
          · have f24 := cmp_gt_t c24 (by norm_num)
            obtain ⟨_, _, _, r24t⟩ := leanSphincs_block_3277_taken_packed (by chain_stk) c24 r21t
            obtain ⟨_, _, _, r27⟩ := leanSphincs_block_3748_packed (by chain_stk) r24t
            obtain ⟨_, _, _, r28⟩ := leanSphincs_block_4092_packed (by chain_stk) hret r27
            have hx : chainDigit d = 4 := by unfold chainDigit; omega
            rw [hx]
            exact ⟨_, _, _, r28⟩
      · have f20 := cmp_lt_t c20 (by norm_num)
        obtain ⟨_, _, _, r20t⟩ := leanSphincs_block_2808_taken_packed (by chain_stk) c20 r11t
        rcases eq_or_ne ((UInt256.lt d (UInt256.ofNat 14474011154664524427946373126085988481658748083205070504932198000989141204992))) (UInt256.ofNat 0) with c29 | c29
        · have f29 := cmp_lt_f c29 (by norm_num)
          obtain ⟨_, _, _, r29f⟩ := leanSphincs_block_4224_fallthrough_packed (by chain_stk) c29 r20t
          rcases eq_or_ne ((UInt256.gt (UInt256.ofNat 21711016731996786641919559689128982722488122124807605757398297001483711807488) d)) (UInt256.ofNat 0) with c30 | c30
          · have f30 := cmp_gt_f c30 (by norm_num)
            obtain ⟨_, _, _, r30f⟩ := leanSphincs_block_4264_fallthrough_packed (by chain_stk) c30 r29f
            obtain ⟨_, _, _, r31⟩ := leanSphincs_block_4302_packed (by chain_stk) r30f
            obtain ⟨_, _, _, r32⟩ := leanSphincs_block_4646_packed (by chain_stk) hret r31
            have hx : chainDigit d = 3 := by unfold chainDigit; omega
            rw [hx]
            exact ⟨_, _, _, r32⟩
          · have f30 := cmp_gt_t c30 (by norm_num)
            obtain ⟨_, _, _, r30t⟩ := leanSphincs_block_4264_taken_packed (by chain_stk) c30 r29f
            obtain ⟨_, _, _, r33⟩ := leanSphincs_block_4820_packed (by chain_stk) r30t
            obtain ⟨_, _, _, r34⟩ := leanSphincs_block_5164_packed (by chain_stk) hret r33
            have hx : chainDigit d = 2 := by unfold chainDigit; omega
            rw [hx]
            exact ⟨_, _, _, r34⟩
        · have f29 := cmp_lt_t c29 (by norm_num)
          obtain ⟨_, _, _, r29t⟩ := leanSphincs_block_4224_taken_packed (by chain_stk) c29 r20t
          rcases eq_or_ne ((UInt256.gt (UInt256.ofNat 7237005577332262213973186563042994240829374041602535252466099000494570602496) d)) (UInt256.ofNat 0) with c35 | c35
          · have f35 := cmp_gt_f c35 (by norm_num)
            obtain ⟨_, _, _, r35f⟩ := leanSphincs_block_5382_fallthrough_packed (by chain_stk) c35 r29t
            obtain ⟨_, _, _, r36⟩ := leanSphincs_block_5421_packed (by chain_stk) r35f
            obtain ⟨_, _, _, r37⟩ := leanSphincs_block_5765_packed (by chain_stk) hret r36
            have hx : chainDigit d = 1 := by unfold chainDigit; omega
            rw [hx]
            exact ⟨_, _, _, r37⟩
          · have f35 := cmp_gt_t c35 (by norm_num)
            obtain ⟨_, _, _, r35t⟩ := leanSphincs_block_5382_taken_packed (by chain_stk) c35 r29t
            obtain ⟨_, _, _, r38⟩ := leanSphincs_block_6025_packed (by chain_stk) r35t
            obtain ⟨_, _, _, r39⟩ := leanSphincs_block_6337_packed (by chain_stk) hret r38
            have hx : chainDigit d = 0 := by unfold chainDigit; omega
            rw [hx]
            exact ⟨_, _, _, r39⟩

/-! ### What the steps compute -/

theorem cmem_out (j : ℕ) (m : ByteArray) (v : UInt256) (i : ℕ) (hi : i < 39 ∨ 72 ≤ i) :
    mb (cmem j m v) i = mb m i := by
  unfold cmem
  rw [show (UInt256.ofNat 39).toNat = 39 from rfl, show (UInt256.ofNat 40).toNat = 40 from rfl,
    mb_wword_out _ _ _ _ (by omega), mb_wword_out _ _ _ _ (by omega)]

/-- A step hashes the 39 bytes before `0x27`, the position and the value. -/
theorem cmem_has {m : ByteArray} {v : UInt256} {Q D : List UInt8} {j : ℕ}
    (hQ : memHas m 0 Q) (hQl : Q.length = 39) (hv : wrep v D) (hj : j < 256) :
    memHas (cmem j m v) 0 (Q ++ [UInt8.ofNat j] ++ D) := by
  refine memHas_append.mpr ⟨memHas_append.mpr ⟨?_, ?_⟩, ?_⟩
  · exact memHas_congr (fun i _ hi => cmem_out j m v i (by omega)) hQ
  · rw [memHas_singleton, hQl]
    unfold cmem
    rw [show (UInt256.ofNat 39).toNat = 39 from rfl, show (UInt256.ofNat 40).toNat = 40 from rfl,
      mb_wword_out _ _ _ _ (by omega), mb_wword, if_pos (by omega), Nat.zero_add, Nat.sub_self]
    rw [wbyte_ofNat _ _ (by omega)]
    congr 1
    rw [show (31 - 0 : ℕ) = 31 from rfl, show j * 2 ^ 248 = j * 256 ^ 31 by norm_num,
      Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt hj]
  · unfold cmem
    simp only [List.length_append, hQl, List.length_singleton, lit_toNat 40 (by norm_num)]
    exact memHas_wword hv _ 40

/-- One step: the value carried is the hash of `Q`, the position and the value. -/
def cstep (Q : List UInt8) (D : List UInt8) (j : ℕ) : List UInt8 :=
  (KEC ⟨(Q ++ [UInt8.ofNat j] ++ D).toArray⟩).toList.take 18

theorem crun_spec (Q : List UInt8) (hQl : Q.length = 39) :
    ∀ (js : List ℕ) (m : ByteArray) (v : UInt256) (D : List UInt8), memHas m 0 Q → wrep v D →
      (∀ j ∈ js, j < 256) →
      wrep (crun js m v).2 (js.foldl (cstep Q) D) ∧ memHas (crun js m v).1 0 Q ∧
        ∀ i, 72 ≤ i → mb (crun js m v).1 i = mb m i
  | [], m, v, D, hQ, hv, _ => ⟨hv, hQ, fun _ _ => rfl⟩
  | j :: js, m, v, D, hQ, hv, hjs => by
    have hj := hjs j (by simp)
    have h1 := cmem_has hQ hQl hv hj
    have hv1 : wrep (cval j m v) (cstep Q D j) :=
      kec_wrep (a := ⟨0⟩) h1 (by simp [hQl, (wrep_len hv)]; rfl)
    obtain ⟨a, b, c⟩ := crun_spec Q hQl js (cmem j m v) (cval j m v) (cstep Q D j)
      (memHas_congr (fun i _ hi => cmem_out j m v i (by omega)) hQ) hv1 (fun j h => hjs j (by simp [h]))
    exact ⟨a, b, fun i hi => (c i hi).trans (cmem_out j m v i (by omega))⟩

theorem foldl_cstep {Q P : List UInt8} {layer tree leaf i : ℕ}
    (hadr : ∀ j < 16, Q ++ [UInt8.ofNat j] = P ++ leanSphincs.Spec.adrs layer tree leanSphincs.Spec.CHAIN leaf i j) :
    ∀ (js : List ℕ) (D : List UInt8), (∀ j ∈ js, j < 16) →
      js.foldl (cstep Q) D = js.foldl (fun value j ↦ Pure.thP P (leanSphincs.Spec.adrs layer tree leanSphincs.Spec.CHAIN leaf i j) value) D
  | [], _, _ => rfl
  | j :: js, D, h => by
    simp only [List.foldl_cons]
    rw [show cstep Q D j = Pure.thP P (leanSphincs.Spec.adrs layer tree leanSphincs.Spec.CHAIN leaf i j) D by
      rw [cstep, thP_eq, hadr j (h j (by simp))]]
    exact foldl_cstep hadr js _ (fun j hj => h j (by simp [hj]))

set_option maxHeartbeats 1000000 in
/-- **`chain`**: from pc 885 with `d, v, ret`, memory that holds `P` and the address up to its last
byte at 0, and `v` carrying `D`, the run returns to `ret` with the end of the chain from the digit
of `d`; the address stays, and memory from `0x48` on is untouched. -/
theorem chain_spec {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {d v ret : UInt256} {R : List UInt256}
    {Q P D : List UInt8} {layer tree leaf i : ℕ}
    (hR : R.length + 8 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (d :: v :: ret :: R) mem aw rdata σ k C)
    (hQ : memHas mem 0 Q) (hQl : Q.length = 39)
    (hadr : ∀ j < 16, Q ++ [UInt8.ofNat j] = P ++ leanSphincs.Spec.adrs layer tree leanSphincs.Spec.CHAIN leaf i j)
    (hv : wrep v D) :
    ∃ v' m' aw k C, RD fork leanSphincsBytecode ee g s0 ret (v' :: R) m' aw rdata σ k C ∧
      wrep v' (Pure.chainP P layer tree leaf i D (chainDigit d) 15) ∧ memHas m' 0 Q ∧
      ∀ i, 72 ≤ i → mb m' i = mb mem i := by
  obtain ⟨aw', k', C', r⟩ := chain_run hR hret h
  have hjs : ∀ j ∈ List.range' (chainDigit d) (15 - chainDigit d), j < 16 := by
    intro j hj; rw [List.mem_range'_1] at hj; omega
  obtain ⟨a, b, c⟩ := crun_spec Q hQl _ mem v D hQ hv (fun j hj => by have := hjs j hj; omega)
  refine ⟨_, _, aw', k', C', r, ?_, b, c⟩
  rw [foldl_cstep hadr _ _ hjs] at a
  exact a

end LeanSphincs
