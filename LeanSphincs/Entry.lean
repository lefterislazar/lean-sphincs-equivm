import LeanSphincs.Common

/-!
# LeanSphincs: from the first instruction to the body of `verify`

pcs 0 to 168 (`LeanSphincs.report.md`; `HANDOFF.md`, section 3): the free-memory pointer, the
size of the calldata, the selector, the call value and the decoding of the five arguments. The
run reaches pc 10469, the body of `verify`, with the arguments on the stack (`bodyStack`) exactly
when `Call.decode?` gives them, and `REVERT` (pcs 13, 32, 165) otherwise.

`entry_walk` composes the summaries of blocks 0 to 165 of `RuntimeBlocks_001.lean`, one branch
at a time; the `c…_iff` lemmas relate their branch conditions to the conjuncts of `decodeOk`, the
condition of `Call.decode?`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

open leanSphincs leanSphincsBlocks

theorem c0_iff (s : ℕ) (hs : s < 2 ^ 256) :
    UInt256.gt (UInt256.ofNat s) (UInt256.ofNat 3) ≠ UInt256.ofNat 0 ↔ 3 < s := by
  rw [u256_gt_ne_zero, lit_toNat _ hs, lit_toNat _ (by norm_num)]

theorem c41_iff (s : ℕ) (hs : s < 2 ^ 256) (h3 : 3 < s) :
    UInt256.slt (UInt256.ofNat s + UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)
      (UInt256.ofNat 160) ≠ UInt256.ofNat 0 ↔ ¬ (164 ≤ s ∧ s < 2 ^ 255 + 4) := by
  have ha : (UInt256.ofNat s + UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932).toNat
      = s - 4 := by
    rw [uadd_toNat, lit_toNat _ hs, lit_toNat _ (by norm_num)]
    unfold UInt256.size; omega
  rw [u256_slt_ne_zero]
  unfold UInt256.sltBool
  have h160 : (UInt256.ofNat 160).toNat = 160 := rfl
  rw [ha, h160]
  simp only [ge_iff_le, show ¬ (2 ^ 255 ≤ 160) by norm_num, if_false]
  have hlt : ∀ a b : UInt256, (decide (a < b) = true) ↔ a.toNat < b.toNat := fun a b => by
    rw [decide_eq_true_iff]; rfl
  split_ifs with h1
  · simp only [true_iff]; omega
  · rw [hlt, ha, h160]; omega

theorem toNat4_eq (b0 b1 b2 b3 : UInt8) :
    Spec.toNat [b0, b1, b2, b3] = 4076699288 ↔ [b0, b1, b2, b3] = Call.selector := by
  simp only [Spec.toNat, List.foldl, Call.selector, List.cons.injEq, and_true]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp <;> omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem c16_iff (cd : ByteArray) :
    UInt256.eq (UInt256.ofNat 4076699288)
        (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))
      ≠ UInt256.ofNat 0 ↔ Call.bytesAt cd 0 4 = Call.selector := by
  rw [u256_eq_ne_zero]
  have hd := toNat_div_eq (uInt256OfByteArray (cd.readBytes 0 32)) (Call.bytesAt cd 0 32) 4 (by norm_num)
    (by simp [Call.bytesAt]) (fun j hj => by rw [getD_bytesAt _ _ _ _ (by omega), wbyte_calldataload _ _ _ (by omega)])
  have ht : (Call.bytesAt cd 0 32).take 4 = Call.bytesAt cd 0 4 := by
    simp only [Call.bytesAt, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.nil_append, List.append_assoc, List.cons_append]
    rfl
  rw [ht] at hd
  have hb : Call.bytesAt cd 0 4 = [cd.data.getD 0 0, cd.data.getD 1 0, cd.data.getD 2 0, cd.data.getD 3 0] := by
    simp [Call.bytesAt, List.range_succ]
  constructor
  · intro h
    have h' := congrArg UInt256.toNat h
    rw [shiftRight_toNat _ _ (by norm_num), show (2:ℕ) ^ 224 = 256 ^ (32 - 4) by norm_num,
      show (⟨0⟩ : UInt256).toNat = 0 from rfl, hd, lit_toNat _ (by norm_num)] at h'
    rw [hb] at h' ⊢; exact (toNat4_eq _ _ _ _).mp h'.symm
  · intro h
    apply u256_inj
    rw [shiftRight_toNat _ _ (by norm_num), show (2:ℕ) ^ 224 = 256 ^ (32 - 4) by norm_num,
      show (⟨0⟩ : UInt256).toNat = 0 from rfl, hd, lit_toNat _ (by norm_num)]
    rw [hb] at h ⊢; exact ((toNat4_eq _ _ _ _).mpr h).symm

theorem cdw_lt (cd : ByteArray) (i : ℕ) : Call.wordAt cd i < 2 ^ 256 := by
  rw [← cdw_toNat]; exact toNat_lt_256pow _

theorem c64_iff (w : UInt256) :
    UInt256.gt w (UInt256.ofNat 18446744073709551615) ≠ UInt256.ofNat 0 ↔ ¬ w.toNat < 2 ^ 64 := by
  rw [u256_gt_ne_zero, lit_toNat _ (by norm_num)]; omega

theorem c113_iff (s : ℕ) (hs : s < 2 ^ 256) (x : UInt256) (hx : x.toNat < 2 ^ 64) :
    UInt256.isZero (UInt256.slt (x + UInt256.ofNat 35) (UInt256.ofNat s)) ≠ UInt256.ofNat 0 ↔
      ¬ (x.toNat + 35 < s ∧ s < 2 ^ 255) := by
  have ha : (x + UInt256.ofNat 35).toNat = x.toNat + 35 := by
    rw [uadd_toNat, lit_toNat _ (by norm_num)]; unfold UInt256.size; omega
  rw [u256_isZero_ne_zero]
  have hiff : UInt256.slt (x + UInt256.ofNat 35) (UInt256.ofNat s) = UInt256.ofNat 0 ↔
      ¬ UInt256.sltBool (x + UInt256.ofNat 35) (UInt256.ofNat s) = true := by
    rw [← u256_slt_ne_zero]; exact not_not.symm
  rw [hiff]
  unfold UInt256.sltBool
  rw [ha, lit_toNat _ hs]
  have hlt : (decide (x + UInt256.ofNat 35 < UInt256.ofNat s) = true) ↔ x.toNat + 35 < s := by
    rw [decide_eq_true_iff]; show (x + UInt256.ofNat 35).toNat < (UInt256.ofNat s).toNat ↔ _
    rw [ha, lit_toNat _ hs]
  simp only [ge_iff_le, show ¬ (2 ^ 255 ≤ x.toNat + 35) by omega, if_false]
  split_ifs with h1
  · simp only [Bool.false_eq_true, not_false_eq_true, true_iff]; omega
  · rw [hlt]; omega

theorem c145_iff (s : ℕ) (hs : s < 2 ^ 256) (x y : UInt256) (hx : x.toNat < 2 ^ 64) (hy : y.toNat < 2 ^ 64) :
    UInt256.gt ((x + y) + UInt256.ofNat 36) (UInt256.ofNat s) ≠ UInt256.ofNat 0 ↔ ¬ x.toNat + y.toNat + 36 ≤ s := by
  rw [u256_gt_ne_zero, uadd_toNat, uadd_toNat, lit_toNat _ hs, lit_toNat 36 (by norm_num)]
  unfold UInt256.size; omega


/-- The condition under which `Call.decode?` decodes. -/
def decodeOk (value : ℕ) (cd : ByteArray) : Prop :=
  164 ≤ cd.size ∧ cd.size < 2 ^ 255 ∧ Call.bytesAt cd 0 4 = Call.selector ∧ value = 0 ∧
    Call.wordAt cd 132 < 2 ^ 64 ∧ Call.wordAt cd 132 + 35 < cd.size ∧
    Call.wordAt cd (Call.wordAt cd 132 + 4) < 2 ^ 64 ∧
    Call.wordAt cd 132 + Call.wordAt cd (Call.wordAt cd 132 + 4) + 36 ≤ cd.size

theorem decode_none_iff (value : ℕ) (cd : ByteArray) : Call.decode? value cd = none ↔ ¬ decodeOk value cd := by
  unfold Call.decode? decodeOk
  dsimp only
  split_ifs with h
  · simp only [reduceCtorEq, false_iff, not_not]; exact h
  · simp only [true_iff]; exact h

theorem wei_iff (w : UInt256) : w ≠ UInt256.ofNat 0 ↔ w.toNat ≠ 0 := u256_ne_zero_iff w


/-- The word of the calldata at `i`, as the summaries write `CALLDATALOAD`. -/
def cdWord (ee : ExecutionEnv) (i : ℕ) : UInt256 :=
  uInt256OfByteArray (ee.calldata.readBytes i 32)

/-- The stack at pc 10469, top first: `P`, `root`, `m0`, `m1`, `sig.offset`, `sig.length`. There
is no return address: the body ends in `RETURN`. -/
def bodyStack (ee : ExecutionEnv) : List UInt256 :=
  [cdWord ee 4, cdWord ee 36, cdWord ee 68, cdWord ee 100, UInt256.ofNat 36 + cdWord ee 132,
    cdWord ee (UInt256.ofNat 4 + cdWord ee 132).toNat]

/-- The memory at pc 10469: the free-memory pointer the compiler stores first, which the body
overwrites. -/
def entryMemory : ByteArray :=
  leanSphincsBlocks.leanSphincs_block_0_taken_memory (mem := ByteArray.empty)

section

set_option maxHeartbeats 1000000 in
/-- The entry code: it reverts, and the calldata does not decode, or it reaches the body. -/
theorem entry_walk {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 0) [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hsz : ee.calldata.size < UInt256.size) :
    (¬ decodeOk ee.weiValue.toNat ee.calldata ∧ RDrev fork leanSphincsBytecode g s0) ∨
    (decodeOk ee.weiValue.toNat ee.calldata ∧ ∃ aw k C, RD fork leanSphincsBytecode ee g s0
      (UInt256.ofNat 10469) (bodyStack ee) entryMemory aw ByteArray.empty σ k C) := by
  have hs : ee.calldata.size < 2 ^ 256 := hsz
  by_cases c0 : UInt256.gt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 3) ≠ UInt256.ofNat 0
  swap
  · refine .inl ⟨fun hd => c0 ((c0_iff _ hs).mpr (by unfold decodeOk at hd; omega)), ?_⟩
    exact leanSphincs_block_13 (by simp) (leanSphincs_block_0_fallthrough (by simp) (not_not.mp c0) h)
  have h3 := (c0_iff _ hs).mp c0
  have r16 := leanSphincs_block_0_taken (by simp) c0 h
  by_cases c16 : UInt256.eq (UInt256.ofNat 4076699288)
      (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
        (UInt256.ofNat 224)) ≠ UInt256.ofNat 0
  swap
  · refine .inl ⟨fun hd => c16 ((c16_iff _).mpr hd.2.2.1), ?_⟩
    exact leanSphincs_block_32 (by simp) (leanSphincs_block_16_fallthrough (by simp) (not_not.mp c16) r16)
  have r35 := leanSphincs_block_16_taken (by simp) c16 r16
  by_cases c35 : ee.weiValue ≠ UInt256.ofNat 0
  · refine .inl ⟨fun hd => (wei_iff _).mp c35 hd.2.2.2.1, ?_⟩
    exact leanSphincs_block_165 (by simp) (leanSphincs_block_35_taken (by simp) c35 r35)
  have r41 := leanSphincs_block_35_fallthrough (by simp) (not_not.mp c35) r35
  by_cases c41 : UInt256.slt (UInt256.ofNat ee.calldata.size + UInt256.ofNat
      115792089237316195423570985008687907853269984665640564039457584007913129639932)
      (UInt256.ofNat 160) ≠ UInt256.ofNat 0
  · refine .inl ⟨fun hd => (c41_iff _ hs h3).mp c41 ⟨hd.1, by have := hd.2.1; omega⟩, ?_⟩
    exact leanSphincs_block_165 (by simp) (leanSphincs_block_41_taken (by simp) c41 r41)
  have r83 := leanSphincs_block_41_fallthrough (by simp) (not_not.mp c41) r41
  have hoff := cdw_toNat ee.calldata 132
  by_cases c83 : UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32))
      (UInt256.ofNat 18446744073709551615) ≠ UInt256.ofNat 0
  · refine .inl ⟨fun hd => (c64_iff _).mp c83 (by rw [show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]; exact hd.2.2.2.2.1), ?_⟩
    exact leanSphincs_block_165 (by simp [leanSphincs_block_83_taken_stack]) (leanSphincs_block_83_taken (by simp) c83 r83)
  have r113 := leanSphincs_block_83_fallthrough (by simp) (not_not.mp c83) r83
  have hoff64 : Call.wordAt ee.calldata 132 < 2 ^ 64 := by
    have := (not_congr (c64_iff _)).mp c83; rw [not_not] at this
    rw [← hoff]; exact this
  by_cases c113 : UInt256.isZero (UInt256.slt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32) +
      UInt256.ofNat 35) (UInt256.ofNat ee.calldata.size)) ≠ UInt256.ofNat 0
  · refine .inl ⟨fun hd => (c113_iff _ hs _ (by rw [show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]; exact hoff64)).mp c113
      (by rw [show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]; exact ⟨hd.2.2.2.2.2.1, hd.2.1⟩), ?_⟩
    exact leanSphincs_block_165 (by simp) (leanSphincs_block_113_taken (by simp) c113 r113)
  have r124 := leanSphincs_block_113_fallthrough (by simp) (not_not.mp c113) r113
  have h113 := (not_congr (c113_iff _ hs _ (by rw [show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]; exact hoff64))).mp c113
  rw [not_not, show (UInt256.ofNat 132).toNat = 132 from rfl, hoff] at h113
  have hp4 : (UInt256.ofNat 4 + uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)).toNat =
      Call.wordAt ee.calldata 132 + 4 := by
    rw [uadd_toNat, lit_toNat 4 (by norm_num), show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]
    unfold UInt256.size; omega
  have hlen := cdw_toNat ee.calldata (Call.wordAt ee.calldata 132 + 4)
  by_cases c124 : UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4 +
      uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)).toNat 32))
      (UInt256.ofNat 18446744073709551615) ≠ UInt256.ofNat 0
  · refine .inl ⟨fun hd => (c64_iff _).mp c124 (by rw [hp4, hlen]; exact hd.2.2.2.2.2.2.1), ?_⟩
    exact leanSphincs_block_165 (by simp [leanSphincs_block_124_taken_stack]) (leanSphincs_block_124_taken (by simp) c124 r124)
  have r145 := leanSphincs_block_124_fallthrough (by simp) (not_not.mp c124) r124
  have hlen64 : Call.wordAt ee.calldata (Call.wordAt ee.calldata 132 + 4) < 2 ^ 64 := by
    have := (not_congr (c64_iff _)).mp c124; rw [not_not, hp4, hlen] at this; exact this
  by_cases c145 : UInt256.gt ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32) +
      uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4 +
        uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)).toNat 32)) + UInt256.ofNat 36)
      (UInt256.ofNat ee.calldata.size) ≠ UInt256.ofNat 0
  · refine .inl ⟨fun hd => (c145_iff _ hs _ _ (by rw [show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]; exact hoff64)
      (by rw [hp4, hlen]; exact hlen64)).mp c145 (by
        rw [hp4, hlen, show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]; exact hd.2.2.2.2.2.2.2), ?_⟩
    exact leanSphincs_block_165 (by simp) (leanSphincs_block_145_taken (by simp) c145 r145)
  have r157 := leanSphincs_block_145_fallthrough (by simp) (not_not.mp c145) r145
  have h145 := (not_congr (c145_iff _ hs _ _ (by rw [show (UInt256.ofNat 132).toNat = 132 from rfl, hoff]; exact hoff64)
      (by rw [hp4, hlen]; exact hlen64))).mp c145
  rw [not_not, hp4, hlen, show (UInt256.ofNat 132).toNat = 132 from rfl, hoff] at h145
  have h41 := not_not.mp ((not_congr (c41_iff _ hs h3)).mp c41)
  refine .inr ⟨⟨h41.1, h113.2, (c16_iff _).mp c16, by
      rw [not_not.mp c35]; rfl,
    hoff64, h113.1, hlen64, h145⟩, ?_⟩
  obtain ⟨aw, k, C, r⟩ := leanSphincs_block_157_packed (by simp) r157
  exact ⟨aw, k, C, r⟩

variable {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- Calldata that does not decode, or a call with value: the run reverts. -/
theorem trace_entry_revert
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 0) [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hsz : ee.calldata.size < UInt256.size)
    (hd : Call.decode? ee.weiValue.toNat ee.calldata = none) :
    RDrev fork leanSphincsBytecode g s0 := by
  rcases entry_walk h hsz with ⟨-, hr⟩ | ⟨hok, -⟩
  · exact hr
  · exact absurd hok ((decode_none_iff _ _).mp hd)

/-- Calldata that decodes: the run reaches the body with the arguments on the stack. -/
theorem trace_entry
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 0) [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hsz : ee.calldata.size < UInt256.size) {a : Call.Args}
    (hd : Call.decode? ee.weiValue.toNat ee.calldata = some a) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 10469) (bodyStack ee) entryMemory
      aw ByteArray.empty σ k C := by
  rcases entry_walk h hsz with ⟨hok, -⟩ | ⟨-, hr⟩
  · exact absurd ((decode_none_iff _ _).mpr hok) (by rw [hd]; simp)
  · exact hr

end

end LeanSphincs
