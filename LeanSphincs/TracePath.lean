import LeanSphincs.TraceFors

/-!
# LeanSphincs: `path5` and `path20`

The authentication paths of the hypertree (pcs 9098 to 9447 for the trees of height 5, 9448 to
10854 for the tree of height 20): the climb of `fors` from a node given on the stack, with the
siblings from `p`. `path5_run`/`path20_run` compose the summaries; `path_sem` says, for any
height, that the result is `climb` with `treeNode`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

open leanSphincsBlocks leanSphincs leanSphincs.Spec

/-- The sibling of level `z` of an authentication path: the `z`-th 20 bytes from `p`. -/
def poff : ℕ → UInt256 → UInt256
  | 0, p => p
  | z + 1, p => p + UInt256.ofNat (20 * (z + 1))

def pput (z : ℕ) (x0 p : UInt256) (cd m : ByteArray) (v : UInt256) : ByteArray :=
  cput z x0 (poff z p) cd m v

def pmem (z : ℕ) (x0 x1 p : UInt256) (cd m : ByteArray) (v : UInt256) : ByteArray :=
  (fadr (z + 1) x0 x1).toByteArray.write 0 (pput z x0 p cd m v) (UInt256.ofNat 10).toNat 32

def prun (x0 x1 p : UInt256) (cd : ByteArray) : List ℕ → ByteArray → UInt256 → ByteArray × UInt256
  | [], m, v => (m, v)
  | z :: zs, m, v => prun x0 x1 p cd zs (pmem z x0 x1 p cd m v) (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (pmem z x0 x1 p cd m v))

/-- The memory hashed for the root of a tree of height `L`. -/
def proot (L : ℕ) (x0 x1 p : UInt256) (cd m : ByteArray) (v : UInt256) : ByteArray :=
  let r := prun x0 x1 p cd (List.range (L - 1)) m v
  (UInt256.lor (UInt256.lor (UInt256.shiftRight x0 (UInt256.ofNat L)) x1) (UInt256.ofNat (L * 2 ^ 32))).toByteArray.write 0
    (pput (L - 1) x0 p cd r.1 r.2) (UInt256.ofNat 10).toNat 32

set_option maxHeartbeats 4000000 in
theorem path5_run {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {v x0 p x1 ret : UInt256} {R : List UInt256}
    (hR : R.length + 16 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 9098) (v :: x0 :: p :: x1 :: ret :: R) mem aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 ret
      (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (proot 5 x0 x1 p ee.calldata mem v) :: R)
      (proot 5 x0 x1 p ee.calldata mem v) aw rdata σ k C := by
  obtain ⟨_, _, _, r1⟩ := leanSphincs_block_9098_packed (by simp; omega) h
  obtain ⟨_, _, _, r2⟩ := leanSphincs_block_9284_packed (by simp [leanSphincs_block_9098_stack]; omega) r1
  obtain ⟨_, _, _, r3⟩ := leanSphincs_block_9437_packed (by simp [leanSphincs_block_9284_stack]; omega) hret r2
  exact ⟨_, _, _, r3⟩

set_option maxHeartbeats 4000000 in
theorem path20_run {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {v x0 p x1 ret : UInt256} {R : List UInt256}
    (hR : R.length + 16 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 9448) (v :: x0 :: p :: x1 :: ret :: R) mem aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 ret
      (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (proot 20 x0 x1 p ee.calldata mem v) :: R)
      (proot 20 x0 x1 p ee.calldata mem v) aw rdata σ k C := by
  obtain ⟨_, _, _, r1⟩ := leanSphincs_block_9448_packed (by simp; omega) h
  obtain ⟨_, _, _, r2⟩ := leanSphincs_block_9634_packed (by simp [leanSphincs_block_9448_stack]; omega) r1
  obtain ⟨_, _, _, r3⟩ := leanSphincs_block_9786_packed (by simp [leanSphincs_block_9634_stack]; omega) r2
  obtain ⟨_, _, _, r4⟩ := leanSphincs_block_9975_packed (by simp [leanSphincs_block_9786_stack]; omega) r3
  obtain ⟨_, _, _, r5⟩ := leanSphincs_block_10128_packed (by simp [leanSphincs_block_9975_stack]; omega) r4
  obtain ⟨_, _, _, r6⟩ := leanSphincs_block_10312_packed (by simp [leanSphincs_block_10128_stack]; omega) r5
  obtain ⟨_, _, _, r7⟩ := leanSphincs_block_10470_packed (by simp [leanSphincs_block_10312_stack]; omega) r6
  obtain ⟨_, _, _, r8⟩ := leanSphincs_block_10625_packed (by simp [leanSphincs_block_10470_stack]; omega) r7
  obtain ⟨_, _, _, r9⟩ := leanSphincs_block_10819_packed (by simp [leanSphincs_block_10625_stack]; omega) hret r8
  exact ⟨_, _, _, r9⟩


/-! ### What the paths compute -/

/-- The node of level `z` on the path from leaf `idx` with value `pk`. -/
def pval (P : Bytes) (layer tree idx : ℕ) (pk auth : Bytes) : ℕ → Bytes
  | 0 => pk
  | z + 1 => Pure.treeNodeP P layer tree (z + 1) (idx / 2 ^ (z + 1))
      (if idx / 2 ^ z % 2 = 0 then pval P layer tree idx pk auth z ++ (auth.drop (20 * z)).take 20
       else (auth.drop (20 * z)).take 20 ++ pval P layer tree idx pk auth z)

theorem climb_eq (P : Bytes) (layer tree idx : ℕ) (pk auth : Bytes) (L : ℕ) (hl : auth.length = 20 * L) :
    Pure.climbP (Pure.treeNodeP P layer tree) pk idx (chunks auth N) = pval P layer tree idx pk auth L := by
  unfold Pure.climbP
  rw [show Spec.N = 19 + 1 from rfl, Chunks.chunks_eq 19 L _ (by rw [hl]), zipIdx_map_range]
  have : ∀ n ≤ L, List.foldl (fun value (x : Bytes × ℕ) ↦ Pure.treeNodeP P layer tree (x.2 + 1) (idx / 2 ^ (x.2 + 1))
      (if idx / 2 ^ x.2 % 2 = 0 then value ++ x.1 else x.1 ++ value)) pk
      ((List.range n).map fun i ↦ (List.take (19 + 1) (List.drop ((19 + 1) * i) auth), i)) =
      pval P layer tree idx pk auth n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
      rfl
  exact this L le_rfl

theorem prun_append (x0 x1 p : UInt256) (cd : ByteArray) :
    ∀ (l1 l2 : List ℕ) (m : ByteArray) (v : UInt256), prun x0 x1 p cd (l1 ++ l2) m v =
      prun x0 x1 p cd l2 (prun x0 x1 p cd l1 m v).1 (prun x0 x1 p cd l1 m v).2
  | [], _, _, _ => rfl
  | z :: l1, l2, m, v => prun_append x0 x1 p cd l1 l2 _ _

theorem poff_toNat (z : ℕ) (p : UInt256) (hp : p.toNat + 20 * z < 2 ^ 256) : (poff z p).toNat = p.toNat + 20 * z := by
  cases z with
  | zero => rfl
  | succ z =>
    show (p + UInt256.ofNat (20 * (z + 1))).toNat = _
    rw [uadd_toNat, tn, Nat.mod_eq_of_lt (show 20 * (z + 1) < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt (show p.toNat + 20 * (z + 1) < UInt256.size by unfold UInt256.size; omega)]

section Path
variable {P auth pk : Bytes} {layer tree : ℕ} {cd : ByteArray} {x0 x1 p : UInt256}

/-- Hashing level `z + 1` of a path, with any word that holds its address. -/
theorem phash (hP : P.length = 20) (L : ℕ) (hL : L ≤ 20) (hal : auth.length = 20 * L) (hauth : memHas cd p.toNat auth)
    (hpsz : p.toNat + 20 * L ≤ cd.size) (hcds : cd.size < 2 ^ 256)
    (z : ℕ) (hz : z < L) {m : ByteArray} {v w : UInt256} (hm0 : memHas m 0 (P.take 10))
    (hv : wrep v (pval P layer tree x0.toNat pk auth z))
    (hw : wb32 w (P.drop 10 ++ adrs layer tree TREE 0 (z + 1) (x0.toNat / 2 ^ (z + 1)))) :
    let M := w.toByteArray.write 0 (pput z x0 p cd m v) (UInt256.ofNat 10).toNat 32
    memHas M 0 (P.take 10) ∧ wrep (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) M) (pval P layer tree x0.toNat pk auth (z + 1)) ∧
      ∀ j, 94 ≤ j → mb M j = mb m j := by
  intro M
  have hS : memHas cd (poff z p).toNat ((auth.drop (20 * z)).take 20) := by
    rw [poff_toNat z p (by omega)]
    exact memHas_take (memHas_drop hauth _ (by omega)) 20
  have hSl : ((auth.drop (20 * z)).take 20).length = 20 := by simp [hal]; omega
  obtain ⟨hM, h0, hf⟩ := clevel_mem (x0 := x0) z (by omega) hP hm0 hv hS hSl
    (by rw [poff_toNat z p (by omega)]; omega) hw
  refine ⟨h0, ?_, hf⟩
  have hil : (if x0.toNat / 2 ^ z % 2 = 0 then pval P layer tree x0.toNat pk auth z ++ (auth.drop (20 * z)).take 20
      else (auth.drop (20 * z)).take 20 ++ pval P layer tree x0.toNat pk auth z).length = 40 := by
    have := wrep_len hv
    split <;> simp only [List.length_append, this, hSl]
  have hk := kec_wrep (a := ⟨0⟩) (n := UInt256.ofNat 82) hM (by
    rw [List.length_append, hil, List.length_append, hP, adrs_length]; rfl)
  rw [pval]
  simp only [Pure.treeNodeP, Pure.thP, show Spec.N = 20 from rfl]
  exact hk

set_option maxHeartbeats 1000000 in
/-- **A path of height `L`**: the root of the tree from leaf `x0` with value `pk`. -/
theorem path_sem (hP : P.length = 20) (L : ℕ) (hL1 : 1 ≤ L) (hL : L ≤ 20) (hal : auth.length = 20 * L)
    (hauth : memHas cd p.toNat auth) (hpsz : p.toNat + 20 * L ≤ cd.size) (hcds : cd.size < 2 ^ 256)
    (hx0 : x0.toNat < 2 ^ L) {m : ByteArray} {v : UInt256} (hm0 : memHas m 0 (P.take 10)) (hv : wrep v pk)
    (hbase : wb32 x1 (P.drop 10 ++ adrs layer tree TREE)) :
    memHas (proot L x0 x1 p cd m v) 0 (P.take 10) ∧
      wrep (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (proot L x0 x1 p cd m v))
        (Pure.climbP (Pure.treeNodeP P layer tree) pk x0.toNat (chunks auth N)) ∧
      ∀ j, 94 ≤ j → mb (proot L x0 x1 p cd m v) j = mb m j := by
  rw [climb_eq P layer tree x0.toNat pk auth L hal]
  have hA : (P.drop 10 ++ be 1 layer ++ be 8 tree ++ be 1 TREE ++ be 4 0).length = 24 := by
    simp [hP, be_length]
  rw [adrs_low] at hbase
  have hx0l : x0.toNat < 2 ^ 32 := lt_of_lt_of_le hx0 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hwz : ∀ z < L, wb32 (fadr (z + 1) x0 x1) (P.drop 10 ++ adrs layer tree TREE 0 (z + 1) (x0.toNat / 2 ^ (z + 1))) := by
    intro z hz
    have := wb32_low hA hbase (z + 1) (by omega) (a := fsh (z + 1) x0)
      (by rw [fsh_toNat _ (by omega)]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx0l)
    rw [fsh_toNat _ (by omega)] at this
    rw [adrs_low]; exact this
  have hlev : ∀ n < L,
      memHas (prun x0 x1 p cd (List.range n) m v).1 0 (P.take 10) ∧
      wrep (prun x0 x1 p cd (List.range n) m v).2 (pval P layer tree x0.toNat pk auth n) ∧
      ∀ j, 94 ≤ j → mb (prun x0 x1 p cd (List.range n) m v).1 j = mb m j := by
    intro n hn
    induction n with
    | zero => exact ⟨hm0, hv, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨i0, iv, iF⟩ := ih (by omega)
      rw [List.range_succ, prun_append]
      obtain ⟨h0', hv', hF'⟩ := phash hP L hL hal hauth hpsz hcds n (by omega) i0 iv (hwz n (by omega))
      exact ⟨h0', hv', fun j hj => (hF' j hj).trans (iF j hj)⟩
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨i0, iv, iF⟩ := hlev L' (by omega)
  have hwL : wb32 (UInt256.lor (UInt256.lor (UInt256.shiftRight x0 (UInt256.ofNat (L' + 1))) x1) (UInt256.ofNat ((L' + 1) * 2 ^ 32)))
      (P.drop 10 ++ adrs layer tree TREE 0 (L' + 1) (x0.toNat / 2 ^ (L' + 1))) := by
    refine wb32_congr (fun j hj => ?_) (hwz L' (by omega))
    unfold fadr
    rw [wbyte_lor, wbyte_lor, wbyte_lor, wbyte_lor, Nat.lor_comm (wbyte x1 j)]; rfl
  obtain ⟨f0, fv, fF⟩ := phash hP (L' + 1) hL hal hauth hpsz hcds L' (by omega) i0 iv hwL
  unfold proot
  simp only [Nat.add_sub_cancel]
  exact ⟨f0, fv, fun j hj => (fF j hj).trans (iF j hj)⟩

end Path

end LeanSphincs
