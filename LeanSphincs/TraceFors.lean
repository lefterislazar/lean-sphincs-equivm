import LeanSphincs.TraceWots

/-!
# LeanSphincs: `fors`

`fors` (pcs 169 to 884) computes the root of one FORS tree from its opening: the leaf from the
secret value, then the 10 levels of the climb, unrolled. The word on top is `c·1024 + s`, tree `c`
and leaf `s`: its shifts give both the bit of each level and the index in the address. `fors_run`
composes the five summaries (the terms are those of `fput`/`fmem`/`frun` by definition);
`fors_spec` says the result is `forsRoot`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

open leanSphincsBlocks leanSphincs leanSphincs.Spec

theorem be4_getD (x k : ℕ) (hk : k < 4) : (be 4 x).getD k 0 = UInt8.ofNat (x / 256 ^ (3 - k) % 256) := by
  have e : ∀ n : ℕ, UInt8.ofNat n = UInt8.ofNat (n % 256) := fun n => UInt8.toNat.inj (by simp [UInt8.toNat_ofNat'])
  interval_cases k <;> simp [be, List.range_succ, Nat.toUInt8] <;> exact e _

/-- OR-ing the two low address words into a word whose low 8 bytes are zero. -/
theorem wb32_low {w a : UInt256} {A : List UInt8} (hA : A.length = 24) (hw : wb32 w (A ++ be 4 0 ++ be 4 0))
    (z : ℕ) (hz : z < 256) (ha : a.toNat < 2 ^ 32) :
    wb32 (UInt256.lor (UInt256.lor w a) (UInt256.ofNat (z * 2 ^ 32))) (A ++ be 4 z ++ be 4 a.toNat) := by
  refine ⟨by simp [hA, be_length], fun j hj => ?_⟩
  have h := hw.2 j hj
  have hzl : z * 2 ^ 32 < 2 ^ 256 := by omega
  rw [wbyte_lor, wbyte_lor, wbyte_ofNat _ _ hzl]
  unfold wbyte at h ⊢
  by_cases hj24 : j < 24
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)] at h ⊢
    have h1 : a.toNat / 256 ^ (31 - j) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le ha
      (by calc (2 : ℕ) ^ 32 ≤ 256 ^ 8 := by norm_num
            _ ≤ 256 ^ (31 - j) := Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : z * 2 ^ 32 / 256 ^ (31 - j) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (show z * 2 ^ 32 < 2 ^ 40 by omega)
      (by calc (2 : ℕ) ^ 40 ≤ 256 ^ 8 := by norm_num
            _ ≤ 256 ^ (31 - j) := Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2, Nat.zero_mod, Nat.or_zero, Nat.or_zero]; exact h
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)] at h ⊢
    rw [hA] at h ⊢
    have hw0 : w.toNat / 256 ^ (31 - j) % 256 = 0 := by
      have e : (be 4 0 ++ be 4 0).getD (j - 24) 0 = 0 := by
        have : j - 24 < 8 := by omega
        generalize j - 24 = q at this
        interval_cases q <;> rfl
      rw [e] at h
      have := congrArg UInt8.toNat h
      rw [UInt8.toNat_ofNat'] at this
      have hl : w.toNat / 256 ^ (31 - j) % 256 < 256 := Nat.mod_lt _ (by norm_num)
      norm_num at this; omega
    rw [hw0, Nat.zero_or]
    have hj' : j - 24 < 8 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, j = 24 + k := ⟨j - 24, by omega⟩
    rw [Nat.add_sub_cancel_left]
    by_cases hk : k < 4
    · rw [List.getD_append _ _ _ _ (by rw [be_length]; exact hk), be4_getD _ _ hk]
      have h1 : a.toNat / 256 ^ (31 - (24 + k)) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le ha
        (by calc (2 : ℕ) ^ 32 = 256 ^ 4 := by norm_num
              _ ≤ 256 ^ (31 - (24 + k)) := Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h1, Nat.zero_mod, Nat.zero_or]
      congr 1
      rw [show 31 - (24 + k) = (3 - k) + 4 by omega, pow_add, show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num,
        Nat.mul_comm (256 ^ (3 - k)), ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by norm_num)]
    · rw [List.getD_append_right _ _ _ _ (by rw [be_length]; omega), be_length, be4_getD _ _ (by omega)]
      have h2 : z * 2 ^ 32 / 256 ^ (31 - (24 + k)) % 256 = 0 := by
        rw [show (2 : ℕ) ^ 32 = 256 ^ (31 - (24 + k)) * 256 ^ (k - 3) by
          rw [← pow_add, show 31 - (24 + k) + (k - 3) = 4 by omega]; norm_num,
          ← Nat.mul_assoc, Nat.mul_comm z, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        obtain ⟨e, he⟩ : ∃ e, k - 3 = e + 1 := ⟨k - 4, by omega⟩
        rw [he, pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      rw [h2, Nat.or_zero, show 31 - (24 + k) = 3 - (k - 4) by omega]


/-! ### `fors`, the code -/

/-- The 0x2a3e word: its byte 0 is `0x2a`, its byte 1 is `0x3e`, the two child slots. -/
def fK : ℕ := 19106684158513448140113779173033920830158410860812943413127049460778390257664

/-- `x0 >> z`, as the code writes it (no shift at level 0). -/
def fsh : ℕ → UInt256 → UInt256
  | 0, x => x
  | z + 1, x => UInt256.shiftRight x (UInt256.ofNat (z + 1))

/-- The slot of the node of level `z`: `0x2a` when it is a left child, `0x3e` when right. -/
def fpos (z : ℕ) (x0 : UInt256) : UInt256 :=
  UInt256.byteAt (UInt256.land (fsh z x0) (UInt256.ofNat 1)) (UInt256.ofNat fK)

/-- The node of level `z` in its slot and its sibling, from `q` in the calldata, in the other. -/
def cput (z : ℕ) (x0 q : UInt256) (cd m : ByteArray) (v : UInt256) : ByteArray :=
  cd.write q.toNat (v.toByteArray.write 0 m (fpos z x0).toNat 32)
    (UInt256.sub (UInt256.ofNat 104) (fpos z x0)).toNat (UInt256.ofNat 20).toNat

/-- In `fors` the sibling of level `z` is the `z+1`-th 20 bytes after `p`. -/
def fput (z : ℕ) (x0 p : UInt256) (cd m : ByteArray) (v : UInt256) : ByteArray :=
  cput z x0 (p + UInt256.ofNat (20 * (z + 1))) cd m v

/-- The address word of level `z`. -/
def fadr (z : ℕ) (x0 x1 : UInt256) : UInt256 :=
  UInt256.lor (UInt256.lor x1 (fsh z x0)) (UInt256.ofNat (z * 2 ^ 32))

/-- The memory hashed for level `z + 1`. -/
def fmem (z : ℕ) (x0 x1 p : UInt256) (cd m : ByteArray) (v : UInt256) : ByteArray :=
  (fadr (z + 1) x0 x1).toByteArray.write 0 (fput z x0 p cd m v) (UInt256.ofNat 10).toNat 32

/-- Levels `zs` of the climb: the memory and the node. -/
def frun (x0 x1 p : UInt256) (cd : ByteArray) : List ℕ → ByteArray → UInt256 → ByteArray × UInt256
  | [], m, v => (m, v)
  | z :: zs, m, v => frun x0 x1 p cd zs (fmem z x0 x1 p cd m v) (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (fmem z x0 x1 p cd m v))

/-- The memory hashed for the leaf. -/
def fleafm (x0 x1 p : UInt256) (cd m : ByteArray) : ByteArray :=
  (UInt256.lor x1 x0).toByteArray.write 0
    ((uInt256OfByteArray (cd.readBytes p.toNat 32)).toByteArray.write 0 m (UInt256.ofNat 42).toNat 32)
    (UInt256.ofNat 10).toNat 32

/-- The memory hashed for the root. -/
def froot (x0 x1 p : UInt256) (cd m : ByteArray) : ByteArray :=
  let r := frun x0 x1 p cd (List.range 9) (fleafm x0 x1 p cd m)
    (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (fleafm x0 x1 p cd m))
  (UInt256.lor (UInt256.lor (UInt256.shiftRight x0 (UInt256.ofNat 10)) x1) (UInt256.ofNat (10 * 2 ^ 32))).toByteArray.write 0
    (fput 9 x0 p cd r.1 r.2) (UInt256.ofNat 10).toNat 32

set_option maxHeartbeats 4000000 in
/-- **`fors`, the code**: from pc 169 with `x0, x1, p, ret` the run returns to `ret` with the
hash of `froot`. -/
theorem fors_run {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 p ret : UInt256} {R : List UInt256}
    (hR : R.length + 16 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (x0 :: x1 :: p :: ret :: R) mem aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 ret
      (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (froot x0 x1 p ee.calldata mem) :: R)
      (froot x0 x1 p ee.calldata mem) aw rdata σ k C := by
  obtain ⟨_, _, _, r1⟩ := leanSphincs_block_169_packed (by simp; omega) h
  obtain ⟨_, _, _, r2⟩ := leanSphincs_block_352_packed (by simp [leanSphincs_block_169_stack]; omega) r1
  obtain ⟨_, _, _, r3⟩ := leanSphincs_block_509_packed (by simp [leanSphincs_block_352_stack]; omega) r2
  obtain ⟨_, _, _, r4⟩ := leanSphincs_block_661_packed (by simp [leanSphincs_block_509_stack]; omega) r3
  obtain ⟨_, _, _, r5⟩ := leanSphincs_block_851_packed (by simp [leanSphincs_block_661_stack]; omega) hret r4
  exact ⟨_, _, _, r5⟩


/-! ### `fors`, one level -/

theorem u256_ext {a b : UInt256} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; simp only [UInt256.toNat] at h; congr; exact Fin.ext h

theorem fsh_toNat (z : ℕ) (hz : z < 256) (x : UInt256) : (fsh z x).toNat = x.toNat / 2 ^ z := by
  cases z with
  | zero => simp [fsh]
  | succ z => exact shiftRight_toNat x (z + 1) hz

/-- The slot of the node of level `z`, by its bit. -/
theorem fpos_eq (z : ℕ) (hz : z < 256) (x0 : UInt256) :
    fpos z x0 = if x0.toNat / 2 ^ z % 2 = 0 then UInt256.ofNat 42 else UInt256.ofNat 62 := by
  have hl : UInt256.land (fsh z x0) (UInt256.ofNat 1) = UInt256.ofNat (x0.toNat / 2 ^ z % 2) := by
    apply u256_ext
    rw [uland_toNat, fsh_toNat z hz, show (UInt256.ofNat 1).toNat = 1 from rfl, Nat.and_one_is_mod, tn]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))).symm
  unfold fpos
  rw [hl]
  rcases Nat.mod_two_eq_zero_or_one (x0.toNat / 2 ^ z) with h | h <;> rw [h]
  · decide +kernel
  · decide +kernel

/-- The bytes hashed for a level: `P`, the address, then the node and its sibling in order. -/
theorem clevel_mem {cd m : ByteArray} {x0 q v w : UInt256} {P N S A : Bytes} (z : ℕ) (hz : z < 256)
    (hP : P.length = 20) (hm0 : memHas m 0 (P.take 10)) (hv : wrep v N) (hS : memHas cd q.toNat S)
    (hSl : S.length = 20) (hcd : q.toNat + 20 ≤ cd.size) (hw : wb32 w (P.drop 10 ++ A)) :
    memHas (w.toByteArray.write 0 (cput z x0 q cd m v) (UInt256.ofNat 10).toNat 32) 0
        (P ++ A ++ (if x0.toNat / 2 ^ z % 2 = 0 then N ++ S else S ++ N)) ∧
      memHas (w.toByteArray.write 0 (cput z x0 q cd m v) (UInt256.ofNat 10).toNat 32) 0 (P.take 10) ∧
      ∀ j, 94 ≤ j → mb (w.toByteArray.write 0 (cput z x0 q cd m v) (UInt256.ofNat 10).toNat 32) j = mb m j := by
  have hNl := wrep_len hv
  have hAl : A.length = 22 := by have := hw.1; simp [hP] at this; omega
  have e10 : (UInt256.ofNat 10).toNat = 10 := rfl
  have e20 : (UInt256.ofNat 20).toNat = 20 := rfl
  unfold cput
  rw [fpos_eq z hz, e10, e20]
  have h8 : ∀ (M0 : ByteArray) (L : Bytes), memHas M0 0 (P.take 10) → memHas M0 42 L →
      memHas (w.toByteArray.write 0 M0 10 32) 0 (P ++ A ++ L) := by
    intro M0 L h0 h40
    rw [List.append_assoc]
    refine memHas_P_adrs hP (memHas_wword_frame h0 _ _ (by left; simp [hP])) ?_
    rw [← List.append_assoc, memHas_append]
    refine ⟨memHas_wb32 hw _ _, ?_⟩
    rw [List.length_append, List.length_drop, hP, hAl]
    exact memHas_wword_frame h40 _ _ (by right; omega)
  split_ifs with hb
  · rw [show (UInt256.ofNat 42).toNat = 42 from rfl, show (UInt256.sub (UInt256.ofNat 104) (UInt256.ofNat 42)).toNat = 62 from rfl]
    have k0 : memHas (cd.write q.toNat (v.toByteArray.write 0 m 42 32) 62 20) 0 (P.take 10) :=
      memHas_write_frame (memHas_wword_frame hm0 _ _ (by left; simp [hP])) _ _ _ hcd (by left; simp [hP])
    refine ⟨h8 _ _ k0 ?_, memHas_wword_frame k0 _ _ (by left; simp [hP]), fun j hj => ?_⟩
    · rw [memHas_append, hNl]
      refine ⟨memHas_write_frame (memHas_wword hv _ _) _ _ _ hcd (by left; omega), ?_⟩
      have := memHas_write (m := v.toByteArray.write 0 m 42 32) hS 62 20 (by simp [hSl]) hcd
      rw [List.take_of_length_le (by simp [hSl])] at this
      exact this
    · rw [mb_wword_out _ _ _ _ (by omega), mb_write _ _ _ _ _ _ hcd, if_neg (by omega), mb_wword_out _ _ _ _ (by omega)]
  · rw [show (UInt256.ofNat 62).toNat = 62 from rfl, show (UInt256.sub (UInt256.ofNat 104) (UInt256.ofNat 62)).toNat = 42 from rfl]
    have k0 : memHas (cd.write q.toNat (v.toByteArray.write 0 m 62 32) 42 20) 0 (P.take 10) :=
      memHas_write_frame (memHas_wword_frame hm0 _ _ (by left; simp [hP])) _ _ _ hcd (by left; simp [hP])
    refine ⟨h8 _ _ k0 ?_, memHas_wword_frame k0 _ _ (by left; simp [hP]), fun j hj => ?_⟩
    · rw [memHas_append, hSl]
      refine ⟨?_, memHas_write_frame (memHas_wword hv _ _) _ _ _ hcd (by right; omega)⟩
      have := memHas_write (m := v.toByteArray.write 0 m 62 32) hS 42 20 (by simp [hSl]) hcd
      rw [List.take_of_length_le (by simp [hSl])] at this
      exact this
    · rw [mb_wword_out _ _ _ _ (by omega), mb_write _ _ _ _ _ _ hcd, if_neg (by omega), mb_wword_out _ _ _ _ (by omega)]

/-! ### `fors`, the model's side -/

/-- The node of level `z` on the path of leaf `s` of FORS tree `c`. -/
def fval (P : Bytes) (tree leaf c s : ℕ) (opening : Bytes) : ℕ → Bytes
  | 0 => Pure.forsNodeP P tree leaf c 0 s (opening.take 20)
  | z + 1 => Pure.forsNodeP P tree leaf c (z + 1) (s / 2 ^ (z + 1))
      (if s / 2 ^ z % 2 = 0 then fval P tree leaf c s opening z ++ (opening.drop (20 * (z + 1))).take 20
       else (opening.drop (20 * (z + 1))).take 20 ++ fval P tree leaf c s opening z)

theorem forsRoot_eq (P : Bytes) (tree leaf s : ℕ) (opening : Bytes) (c : ℕ) (hol : opening.length = 220) :
    Pure.forsRootP P tree leaf s opening c = fval P tree leaf c s opening 10 := by
  unfold Pure.forsRootP Pure.climbP
  rw [show Spec.N = 19 + 1 from rfl, Chunks.chunks_eq 19 10 _ (by simp [hol]), zipIdx_map_range]
  have : ∀ n ≤ 10, List.foldl (fun value (x : Bytes × ℕ) ↦ Pure.forsNodeP P tree leaf c (x.2 + 1) (s / 2 ^ (x.2 + 1))
      (if s / 2 ^ x.2 % 2 = 0 then value ++ x.1 else x.1 ++ value))
      (Pure.forsNodeP P tree leaf c 0 s (List.take (19 + 1) opening))
      ((List.range n).map fun i ↦ (List.take (19 + 1) (List.drop ((19 + 1) * i) (List.drop (19 + 1) opening)), i)) =
      fval P tree leaf c s opening n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.drop_drop, fval]
      rw [show 19 + 1 + (19 + 1) * n = 20 * (n + 1) by ring]
  exact this 10 le_rfl

theorem fdiv (c s z : ℕ) (hs : s < 1024) (hz : z ≤ 10) : (c * 1024 + s) / 2 ^ z = c * 2 ^ (10 - z) + s / 2 ^ z := by
  rw [show c * 1024 = c * 2 ^ (10 - z) * 2 ^ z by
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hz]; norm_num, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.add_comm]

theorem fbit (c s z : ℕ) (hs : s < 1024) (hz : z < 10) : (c * 1024 + s) / 2 ^ z % 2 = s / 2 ^ z % 2 := by
  rw [fdiv c s z hs (by omega), show 10 - z = (9 - z) + 1 by omega, pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]

theorem wb32_congr {a b : UInt256} {L : List UInt8} (h : ∀ j < 32, wbyte a j = wbyte b j) (ha : wb32 a L) : wb32 b L :=
  ⟨ha.1, fun j hj => by rw [← h j hj]; exact ha.2 j hj⟩

theorem adrs_low (P : Bytes) (layer tree ty kp w2 w3 : ℕ) :
    P.drop 10 ++ adrs layer tree ty kp w2 w3 =
      (P.drop 10 ++ be 1 layer ++ be 8 tree ++ be 1 ty ++ be 4 kp) ++ be 4 w2 ++ be 4 w3 := by
  simp [adrs]


/-! ### What `fors` computes -/

theorem frun_append (x0 x1 p : UInt256) (cd : ByteArray) :
    ∀ (l1 l2 : List ℕ) (m : ByteArray) (v : UInt256), frun x0 x1 p cd (l1 ++ l2) m v =
      frun x0 x1 p cd l2 (frun x0 x1 p cd l1 m v).1 (frun x0 x1 p cd l1 m v).2
  | [], _, _, _ => rfl
  | z :: l1, l2, m, v => frun_append x0 x1 p cd l1 l2 _ _

theorem t8 : (UInt256.ofNat 10).toNat = 10 := rfl
theorem t40 : (UInt256.ofNat 42).toNat = 42 := rfl

section Fors
variable {P opening : Bytes} {tree leaf c s : ℕ} {cd : ByteArray} {x0 x1 p : UInt256}

/-- Hashing level `z + 1`, with any word that holds its address. -/
theorem fhash (hP : P.length = 20) (hol : opening.length = 220) (hsig : memHas cd p.toNat opening)
    (hpsz : p.toNat + 220 ≤ cd.size) (hp : p.toNat + 220 < 2 ^ 256) (hx0 : x0.toNat = c * 1024 + s) (hs : s < 1024)
    (z : ℕ) (hz : z ≤ 9) {m : ByteArray} {v w : UInt256} (hm0 : memHas m 0 (P.take 10))
    (hv : wrep v (fval P tree leaf c s opening z))
    (hw : wb32 w (P.drop 10 ++ adrs 0 tree FORS_TREE leaf (z + 1) (c * 2 ^ (9 - z) + s / 2 ^ (z + 1)))) :
    let M := w.toByteArray.write 0 (fput z x0 p cd m v) (UInt256.ofNat 10).toNat 32
    memHas M 0 (P.take 10) ∧ wrep (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) M) (fval P tree leaf c s opening (z + 1)) ∧
      ∀ j, 94 ≤ j → mb M j = mb m j := by
  intro M
  have hS : memHas cd (p.toNat + 20 * (z + 1)) ((opening.drop (20 * (z + 1))).take 20) :=
    memHas_take (memHas_drop hsig _ (by omega)) 20
  have hSl : ((opening.drop (20 * (z + 1))).take 20).length = 20 := by simp [hol]; omega
  have hpz : (p + UInt256.ofNat (20 * (z + 1))).toNat = p.toNat + 20 * (z + 1) := by
    rw [uadd_toNat, tn, Nat.mod_eq_of_lt (show 20 * (z + 1) < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt (show p.toNat + 20 * (z + 1) < UInt256.size by unfold UInt256.size; omega)]
  rw [← hpz] at hS
  obtain ⟨hM, h0, hf⟩ := clevel_mem (x0 := x0) z (by omega) hP hm0 hv hS hSl (by omega) hw
  refine ⟨h0, ?_, hf⟩
  have hil : (if x0.toNat / 2 ^ z % 2 = 0 then fval P tree leaf c s opening z ++ (opening.drop (20 * (z + 1))).take 20
      else (opening.drop (20 * (z + 1))).take 20 ++ fval P tree leaf c s opening z).length = 40 := by
    have := wrep_len hv
    split <;> simp only [List.length_append, this, hSl]
  have hk := kec_wrep (a := ⟨0⟩) (n := UInt256.ofNat 82) hM (by
    rw [List.length_append, hil, List.length_append, hP, adrs_length]; rfl)
  rw [hx0, fbit c s z hs (by omega)] at hk
  rw [fval]
  simp only [Pure.forsNodeP, Pure.thP, show A - (z + 1) = 9 - z by unfold A; omega, show Spec.N = 20 from rfl]
  exact hk

set_option maxHeartbeats 1000000 in
/-- **`fors`**: from pc 169 with `c·1024 + s`, the base address word, the opening's place and `ret`,
the run returns to `ret` with the root of FORS tree `c`, as `forsRoot` says. -/
theorem fors_spec {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256} {R : List UInt256}
    (hR : R.length + 16 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true)
    (hP : P.length = 20) (hol : opening.length = 220) (hsig : memHas ee.calldata p.toNat opening)
    (hpsz : p.toNat + 220 ≤ ee.calldata.size) (hcds : ee.calldata.size < 2 ^ 256)
    (hx0 : x0.toNat = c * 1024 + s) (hs : s < 1024) (hc : c < 17)
    (hm0 : memHas mem 0 (P.take 10)) (hbase : wb32 x1 (P.drop 10 ++ adrs 0 tree FORS_TREE leaf))
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (x0 :: x1 :: p :: ret :: R) mem aw rdata σ k C) :
    ∃ w m' aw k C, RD fork leanSphincsBytecode ee g s0 ret (w :: R) m' aw rdata σ k C ∧
      wrep w (Pure.forsRootP P tree leaf s opening c) ∧ memHas m' 0 (P.take 10) ∧ ∀ j, 94 ≤ j → mb m' j = mb mem j := by
  obtain ⟨aw', k', C', r⟩ := fors_run hR hret h
  refine ⟨_, _, _, _, _, r, ?_⟩
  have hp : p.toNat + 220 < 2 ^ 256 := by omega
  have hA : (P.drop 10 ++ be 1 0 ++ be 8 tree ++ be 1 FORS_TREE ++ be 4 leaf).length = 24 := by
    simp [hP, be_length]
  rw [adrs_low] at hbase
  have hx0l : x0.toNat < 2 ^ 32 := by omega
  -- the address words
  have hwz : ∀ z ≤ 9, wb32 (fadr (z + 1) x0 x1)
      (P.drop 10 ++ adrs 0 tree FORS_TREE leaf (z + 1) (c * 2 ^ (9 - z) + s / 2 ^ (z + 1))) := by
    intro z hz
    have hsh : (fsh (z + 1) x0).toNat = c * 2 ^ (9 - z) + s / 2 ^ (z + 1) := by
      rw [fsh_toNat _ (by omega), hx0, fdiv c s _ hs (by omega), show 10 - (z + 1) = 9 - z by omega]
    have := wb32_low hA hbase (z + 1) (by omega) (a := fsh (z + 1) x0)
      (by rw [fsh_toNat _ (by omega)]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx0l)
    rw [hsh] at this
    rw [adrs_low]; exact this
  -- the leaf
  have hleaf : wb32 (UInt256.lor x1 x0) (P.drop 10 ++ adrs 0 tree FORS_TREE leaf 0 (c * 2 ^ (10 - 0) + s / 2 ^ 0)) := by
    have := wb32_low hA hbase 0 (by omega) hx0l
    rw [hx0, ← adrs_low, show c * 1024 + s = c * 2 ^ (10 - 0) + s / 2 ^ 0 by simp] at this
    refine wb32_congr (fun j hj => ?_) this
    rw [wbyte_lor, wbyte_ofNat _ _ (by norm_num)]; simp
  have hcdl : wrep (uInt256OfByteArray (ee.calldata.readBytes p.toNat 32)) (opening.take 20) :=
    wrep_cdl (by simp [hol]) (memHas_take hsig 20)
  have hL0 : memHas (fleafm x0 x1 p ee.calldata mem) 0 (P.take 10) := by
    unfold fleafm
    exact memHas_wword_frame (memHas_wword_frame hm0 _ _ (by left; simp only [List.length_take, hP, t40]; omega)) _ _
      (by left; simp only [List.length_take, hP, t8]; omega)
  have hL : memHas (fleafm x0 x1 p ee.calldata mem) 0 (P ++ adrs 0 tree FORS_TREE leaf 0 (c * 2 ^ (10 - 0) + s / 2 ^ 0) ++ opening.take 20) := by
    rw [List.append_assoc]
    refine memHas_P_adrs hP hL0 ?_
    rw [← List.append_assoc, memHas_append]
    unfold fleafm
    rw [t8]
    refine ⟨memHas_wb32 hleaf _ _, ?_⟩
    rw [List.length_append, List.length_drop, hP, adrs_length]
    rw [t40]
    exact memHas_wword_frame (memHas_wword hcdl _ _) _ _ (by right; omega)
  have hv0 : wrep (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (fleafm x0 x1 p ee.calldata mem))
      (fval P tree leaf c s opening 0) := by
    have := kec_wrep (a := ⟨0⟩) (n := UInt256.ofNat 62) hL (by simp [hP, adrs_length, hol]; rfl)
    simp only [fval, Pure.forsNodeP, Pure.thP, show A - 0 = 10 - 0 from rfl, show Spec.N = 20 from rfl]
    simpa only [Nat.pow_zero, Nat.div_one] using this
  have hF0 : ∀ j, 94 ≤ j → mb (fleafm x0 x1 p ee.calldata mem) j = mb mem j := by
    intro j hj
    unfold fleafm
    rw [mb_wword_out _ _ _ _ (by simp only [t8]; omega), mb_wword_out _ _ _ _ (by simp only [t40]; omega)]
  -- the levels 1 to 9
  have hlev : ∀ n ≤ 9,
      memHas (frun x0 x1 p ee.calldata (List.range n) (fleafm x0 x1 p ee.calldata mem)
        (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (fleafm x0 x1 p ee.calldata mem))).1 0 (P.take 10) ∧
      wrep (frun x0 x1 p ee.calldata (List.range n) (fleafm x0 x1 p ee.calldata mem)
        (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (fleafm x0 x1 p ee.calldata mem))).2 (fval P tree leaf c s opening n) ∧
      ∀ j, 94 ≤ j → mb (frun x0 x1 p ee.calldata (List.range n) (fleafm x0 x1 p ee.calldata mem)
        (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (fleafm x0 x1 p ee.calldata mem))).1 j = mb mem j := by
    intro n hn
    induction n with
    | zero => exact ⟨hL0, hv0, hF0⟩
    | succ n ih =>
      obtain ⟨i0, iv, iF⟩ := ih (by omega)
      rw [List.range_succ, frun_append]
      obtain ⟨h0', hv', hF'⟩ := fhash hP hol hsig hpsz hp hx0 hs n (by omega) i0 iv (hwz n (by omega))
      exact ⟨h0', hv', fun j hj => (hF' j hj).trans (iF j hj)⟩
  obtain ⟨i0, iv, iF⟩ := hlev 9 le_rfl
  have hw10 : wb32 (UInt256.lor (UInt256.lor (UInt256.shiftRight x0 (UInt256.ofNat 10)) x1) (UInt256.ofNat (10 * 2 ^ 32)))
      (P.drop 10 ++ adrs 0 tree FORS_TREE leaf (9 + 1) (c * 2 ^ (9 - 9) + s / 2 ^ (9 + 1))) := by
    refine wb32_congr (fun j hj => ?_) (hwz 9 le_rfl)
    unfold fadr
    rw [wbyte_lor, wbyte_lor, wbyte_lor, wbyte_lor, Nat.lor_comm (wbyte x1 j)]; rfl
  obtain ⟨f0, fv, fF⟩ := fhash hP hol hsig hpsz hp hx0 hs 9 le_rfl i0 iv hw10
  rw [forsRoot_eq P tree leaf s opening c hol]
  exact ⟨fv, f0, fun j hj => (fF j hj).trans (iF j hj)⟩

end Fors

end LeanSphincs
