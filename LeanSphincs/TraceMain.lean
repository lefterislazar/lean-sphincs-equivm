import LeanSphincs.TracePath
import LeanSphincs.Entry

/-!
# LeanSphincs: main

The main part of the body (pcs 10469 to 11480): the digest, the 16 calls of `fors` and the hash of
their roots, then on each of the three layers `wots` and a path, and the verdict. `main_spec`
says that the run returns `Call.output` of the model's verdict, `verifyP`, with the bytes that
must be zero.

The address words are built from `P` and the digest with shifts and masks; their facts
(`wA0_wb32` and the like) go through the numbers of the words: the model's address as an OR of
its fields (`adrs_or`), and each field of the code's word as a division and a remainder.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanSphincs

open leanSphincs leanSphincs.Spec

/-! ### Numbers of byte strings -/

theorem toNat_foldl (B : List UInt8) (x : ℕ) :
    B.foldl (fun n byte ↦ 256 * n + byte.toNat) x = x * 256 ^ B.length + Spec.toNat B := by
  induction B generalizing x with
  | nil => simp [Spec.toNat]
  | cons b B ih =>
    simp only [List.foldl_cons, Spec.toNat] at ih ⊢
    rw [ih, ih (256 * 0 + b.toNat), List.length_cons, pow_succ]; ring

theorem toNat_app (A B : List UInt8) : Spec.toNat (A ++ B) = Spec.toNat A * 256 ^ B.length + Spec.toNat B := by
  unfold Spec.toNat; rw [List.foldl_append]; exact toNat_foldl B _

theorem toNat_lt (L : List UInt8) : Spec.toNat L < 256 ^ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [Spec.toNat]
  | append_singleton L b ih =>
    rw [spec_toNat_append, List.length_append, List.length_singleton, pow_succ]
    have := b.toNat_lt; omega

theorem toNat_be (k x : ℕ) : Spec.toNat (be k x) = x % 256 ^ k := by
  induction k with
  | zero => simp [be, Spec.toNat, Nat.mod_one]
  | succ k ih =>
    have e : be (k + 1) x = [(x / 256 ^ k).toUInt8] ++ be k x := by
      simp [be, List.range_succ]
    rw [e, toNat_app, ih, be_length, pow_succ, Nat.mod_mul]
    simp [Spec.toNat, Nat.toUInt8, UInt8.toNat_ofNat']
    ring

/-- The byte `j` of a big-endian number of `n` bytes. -/
theorem toNat_byte (L : List UInt8) (j : ℕ) (hj : j < L.length) :
    Spec.toNat L / 256 ^ (L.length - 1 - j) % 256 = (L.getD j 0).toNat := by
  have hL : L = L.take j ++ [L.getD j 0] ++ L.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getD_eq_getElem _ _ hj, ← List.drop_eq_getElem_cons hj,
      List.take_append_drop]
  have hd : (L.drop (j + 1)).length = L.length - 1 - j := by simp; omega
  rw [show Spec.toNat L = _ from congrArg Spec.toNat hL]
  rw [toNat_app, toNat_app, hd, Nat.add_comm _ (Spec.toNat (L.drop (j + 1))), Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (by have := toNat_lt (L.drop (j + 1)); rwa [hd] at this), Nat.zero_add, List.length_singleton,
    pow_one, Nat.add_comm, Nat.add_mul_mod_self_right]
  simp [Spec.toNat, UInt8.toNat_lt]

/-- A word is the 32 bytes of its number. -/
theorem wb32_of_toNat {w : UInt256} {L : List UInt8} (hl : L.length = 32) (h : w.toNat = Spec.toNat L) :
    wb32 w L := by
  refine ⟨hl, fun j hj => ?_⟩
  have := toNat_byte L j (by omega)
  rw [hl, ← h] at this
  unfold wbyte
  rw [show 31 - j = 32 - 1 - j by omega, this, UInt8.ofNat_toNat]

/-- The number of `x` (10 bytes) and an address, as the low 22 bytes of a word. -/
theorem adrs_toNat (X : List UInt8) (layer tree ty kp w2 w3 : ℕ) (h1 : layer < 2 ^ 8) (h2 : tree < 2 ^ 64)
    (h3 : ty < 2 ^ 8) (h4 : kp < 2 ^ 32) (h5 : w2 < 2 ^ 32) (h6 : w3 < 2 ^ 32) :
    Spec.toNat (X ++ adrs layer tree ty kp w2 w3) =
      Spec.toNat X * 2 ^ 176 + layer * 2 ^ 168 + tree * 2 ^ 104 + ty * 2 ^ 96 + kp * 2 ^ 64 + w2 * 2 ^ 32 + w3 := by
  simp only [adrs, ← List.append_assoc, toNat_app, toNat_be, be_length]
  rw [Nat.mod_eq_of_lt (by norm_num; omega), Nat.mod_eq_of_lt (by norm_num; omega), Nat.mod_eq_of_lt (by norm_num; omega),
    Nat.mod_eq_of_lt (by norm_num; omega), Nat.mod_eq_of_lt (by norm_num; omega), Nat.mod_eq_of_lt (by norm_num; omega)]
  norm_num; ring

/-! ### Masks and fields -/

theorem land_mask (x k b : ℕ) : x &&& ((2 ^ k - 1) * 2 ^ b) = (x / 2 ^ b % 2 ^ k) * 2 ^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : b ≤ i
  · rw [Nat.sub_add_cancel h]; simp [h]; exact Bool.and_comm _ _
  · simp [h]

theorem or_add {a b n : ℕ} (ha : a % 2 ^ n = 0) (hb : b < 2 ^ n) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ : ∃ q, a = q * 2 ^ n := ⟨a / 2 ^ n, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)).symm⟩
  rw [← Nat.shiftLeft_eq]; exact (Nat.shiftLeft_add_eq_or_of_lt hb q).symm

theorem or_add' {a b n : ℕ} (ha : a % 2 ^ n = 0) (hb : b < 2 ^ n) : b ||| a = a + b := by
  rw [Nat.lor_comm]; exact or_add ha hb

theorem u_land (a : UInt256) (M : ℕ) (hM : M < 2 ^ 256) : (UInt256.land a (UInt256.ofNat M)).toNat = a.toNat &&& M := by
  rw [uland_toNat, lit_toNat M hM]

theorem u_lor (a b : UInt256) : (UInt256.lor a b).toNat = a.toNat ||| b.toNat := u256_lor_toNat_exact a b

/-- A field of a shifted word. -/
theorem shl_field (x s b k : ℕ) (hsb : s ≤ b) (hbk : b + k ≤ 256) :
    (x * 2 ^ s % 2 ^ 256) / 2 ^ b % 2 ^ k = x / 2 ^ (b - s) % 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
  by_cases hi : i < k
  · simp only [hi, decide_true, Bool.true_and]
    rw [show i + b - s = i + (b - s) by omega]
    simp [show i + b < 256 by omega, show s ≤ i + b by omega]
  · simp [hi]


/-! ### Main: the digest and the words it gives -/

variable {fork : Ethereum.Fork}
open leanSphincsBlocks

/-- The memory hashed for the digest: `R`, `P`, `root`, the frame and the message. -/
def dmem (PW RW M0W M1W off : UInt256) (cd m : ByteArray) : ByteArray :=
  M1W.toByteArray.write 0 (M0W.toByteArray.write 0
    ((UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168).toByteArray.write 0
    ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0
    (RW.toByteArray.write 0 (PW.toByteArray.write 0
    ((uInt256OfByteArray (cd.readBytes off.toNat 32)).toByteArray.write 0 m (⟨0⟩ : UInt256).toNat 32)
    (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 64).toNat 32)
    (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32

/-- The digest word. -/
def dword (PW RW M0W M1W off : UInt256) (cd m : ByteArray) : UInt256 :=
  keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 132) (dmem PW RW M0W M1W off cd m)

/-- `P[8:18]` as the top 10 bytes of a word. -/
def wP (PW : UInt256) : UInt256 :=
  UInt256.land (UInt256.shiftLeft PW (UInt256.ofNat 64))
    (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)

/-- The address word of layer 0 without its key pair: `P[8:18]` and the tree. -/
def wT0 (PW D : UInt256) : UInt256 :=
  UInt256.lor (wP PW) (UInt256.land (UInt256.shiftLeft D (UInt256.ofNat 32))
    (UInt256.ofNat 170141163178059628080016879768632819712))

/-- The address word of layer 0: `P[8:18]`, the tree and the key pair. -/
def wA0 (PW D : UInt256) : UInt256 :=
  UInt256.lor (wT0 PW D) (UInt256.land D (UInt256.ofNat 571849066284996100096))

set_option maxHeartbeats 4000000 in
/-- Main, from its entry to the first call of `fors`. -/
theorem main_start {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {PW RW M0W M1W off len : UInt256} {R : List UInt256}
    (hR : R.length + 40 ≤ 1024) (hlen : UInt256.sub (UInt256.ofNat 5646) len = UInt256.ofNat 0)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 10469) (PW :: RW :: M0W :: M1W :: off :: len :: R) mem aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 169)
      (UInt256.shiftRight (dword PW RW M0W M1W off ee.calldata mem) (UInt256.ofNat 246) ::
        UInt256.lor (wA0 PW (dword PW RW M0W M1W off ee.calldata mem)) (UInt256.ofNat (3 * 2 ^ 96)) ::
        (off + UInt256.ofNat 18) :: UInt256.ofNat 10818 :: off :: UInt256.ofNat 2988 :: UInt256.ofNat 1023 ::
        UInt256.lor (wA0 PW (dword PW RW M0W M1W off ee.calldata mem)) (UInt256.ofNat (3 * 2 ^ 96)) ::
        dword PW RW M0W M1W off ee.calldata mem :: UInt256.ofNat 11221 ::
        wA0 PW (dword PW RW M0W M1W off ee.calldata mem) :: UInt256.ofNat 11242 :: UInt256.ofNat (2 * 2 ^ 96) ::
        wT0 PW (dword PW RW M0W M1W off ee.calldata mem) :: UInt256.ofNat 11264 :: UInt256.ofNat 11390 ::
        UInt256.ofNat 11445 :: UInt256.ofNat (2 * 2 ^ 168 + 2 * 2 ^ 96) :: UInt256.ofNat 5322 :: UInt256.ofNat 262143 ::
        wP PW :: dword PW RW M0W M1W off ee.calldata mem :: off :: UInt256.ofNat 11460 :: PW ::
        UInt256.ofNat 115792089237316195423570985008687907853269979473343705504629955477416800419840 :: RW :: M1W :: R)
      ((UInt256.lor (wA0 PW (dword PW RW M0W M1W off ee.calldata mem)) (UInt256.ofNat (4 * 2 ^ 96))).toByteArray.write 0
        (PW.toByteArray.write 0 (PW.toByteArray.write 0 (dmem PW RW M0W M1W off ee.calldata mem) (⟨0⟩ : UInt256).toNat 32)
          (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 104).toNat 32) aw rdata σ k C := by
  obtain ⟨_, _, _, r1⟩ := leanSphincs_block_10469_fallthrough_packed (by simp; omega) hlen h
  obtain ⟨_, _, _, r2⟩ := leanSphincs_block_10483_packed (by simp [leanSphincs_block_10469_fallthrough_stack]; omega) r1
  obtain ⟨_, _, _, r3⟩ := leanSphincs_block_10774_packed (by simp [leanSphincs_block_10483_stack]; omega) r2
  exact ⟨_, _, _, r3⟩


/-- The return addresses of the 16 calls of `fors`. -/
def fpc (c : ℕ) : ℕ := [10818, 10844, 10871, 10898, 10925, 10952, 10979, 11006, 11034, 11062, 11090, 11118, 11146, 11174, 11202, 11221].getD c 0

/-- The first argument of call `c` of `fors`: `c·1024` and the `c`-th index of the digest. -/
def tc (c : ℕ) (D : UInt256) : UInt256 :=
  UInt256.lor (UInt256.ofNat (c * 1024)) (UInt256.land (UInt256.shiftRight D (UInt256.ofNat (246 - 10 * c))) (UInt256.ofNat 1023))

set_option maxHeartbeats 4000000 in
/-- The blocks between calls `c - 1` and `c` of `fors`, for `c` from 1 to 14: they store root `c - 1`. -/
theorem fors_block {ee : ExecutionEnv} {g : Sat256} {s0 : State} {m : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {w off fb D : UInt256} {R : List UInt256}
    (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ 14) (hR : R.length + 16 ≤ 1024)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (fpc (c - 1)))
      (w :: off :: UInt256.ofNat 2988 :: UInt256.ofNat 1023 :: fb :: D :: R) m aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 169)
      (tc c D :: fb :: (off + UInt256.ofNat (18 + 198 * c)) :: UInt256.ofNat (fpc c) ::
        off :: UInt256.ofNat 2988 :: UInt256.ofNat 1023 :: fb :: D :: R)
      (w.toByteArray.write 0 m (UInt256.ofNat (136 + 18 * (c - 1))).toNat 32) aw rdata σ k C := by
  interval_cases c
  · exact leanSphincs_block_10818_packed (by simp; omega) h
  · exact leanSphincs_block_10844_packed (by simp; omega) h
  · exact leanSphincs_block_10871_packed (by simp; omega) h
  · exact leanSphincs_block_10898_packed (by simp; omega) h
  · exact leanSphincs_block_10925_packed (by simp; omega) h
  · exact leanSphincs_block_10952_packed (by simp; omega) h
  · exact leanSphincs_block_10979_packed (by simp; omega) h
  · exact leanSphincs_block_11006_packed (by simp; omega) h
  · exact leanSphincs_block_11034_packed (by simp; omega) h
  · exact leanSphincs_block_11062_packed (by simp; omega) h
  · exact leanSphincs_block_11090_packed (by simp; omega) h
  · exact leanSphincs_block_11118_packed (by simp; omega) h
  · exact leanSphincs_block_11146_packed (by simp; omega) h
  · exact leanSphincs_block_11174_packed (by simp; omega) h

set_option maxHeartbeats 4000000 in
/-- The block before the last call of `fors`: it stores root 14. -/
theorem fors_block15 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {m : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {w off fb D : UInt256} {R : List UInt256}
    (hR : R.length + 16 ≤ 1024)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (fpc 14))
      (w :: off :: UInt256.ofNat 2988 :: UInt256.ofNat 1023 :: fb :: D :: R) m aw rdata σ k C) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 169)
      (tc 15 D :: fb :: (off + UInt256.ofNat (18 + 198 * 15)) :: R)
      (w.toByteArray.write 0 m (UInt256.ofNat (136 + 18 * 14)).toNat 32) aw rdata σ k C :=
  leanSphincs_block_11202_packed (by simp; omega) h


/-! ### The fields of the address words -/

/-- The number of a word is that of its 32 bytes. -/
theorem toNat_of_wb32 {w : UInt256} {L : List UInt8} (h : wb32 w L) : w.toNat = Spec.toNat L := by
  have := toNat_div_eq w L 32 le_rfl (by rw [h.1]) (fun j hj => by
    have e := h.2 j hj
    rw [← e, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (wbyte_lt w j)])
  rwa [Nat.sub_self, pow_zero, Nat.div_one, List.take_of_length_le (by rw [h.1])] at this

/-- The number of `x` (10 bytes) and an address, as the OR of its fields. -/
theorem adrs_or (X : List UInt8) (hX : X.length = 10) (layer tree ty kp w2 w3 : ℕ) (h1 : layer < 2 ^ 8) (h2 : tree < 2 ^ 64)
    (h3 : ty < 2 ^ 8) (h4 : kp < 2 ^ 32) (h5 : w2 < 2 ^ 32) (h6 : w3 < 2 ^ 32) :
    Spec.toNat (X ++ adrs layer tree ty kp w2 w3) =
      Spec.toNat X * 2 ^ 176 ||| layer * 2 ^ 168 ||| tree * 2 ^ 104 ||| ty * 2 ^ 96 ||| kp * 2 ^ 64 ||| w2 * 2 ^ 32 ||| w3 := by
  have hx := toNat_lt X
  rw [hX] at hx
  rw [adrs_toNat X layer tree ty kp w2 w3 h1 h2 h3 h4 h5 h6]
  rw [or_add (b := layer * 2 ^ 168) (n := 176) (by omega) (by omega), or_add (b := tree * 2 ^ 104) (n := 168) (by omega) (by omega),
    or_add (b := ty * 2 ^ 96) (n := 104) (by omega) (by omega), or_add (b := kp * 2 ^ 64) (n := 96) (by omega) (by omega),
    or_add (b := w2 * 2 ^ 32) (n := 64) (by omega) (by omega), or_add (b := w3) (n := 32) (by omega) (by omega)]

theorem f_shl (D : UInt256) (s k b : ℕ) (hs : s < 256) (hsb : s ≤ b) (hbk : b + k ≤ 256) :
    (UInt256.land (UInt256.shiftLeft D (UInt256.ofNat s)) (UInt256.ofNat ((2 ^ k - 1) * 2 ^ b))).toNat =
      (D.toNat / 2 ^ (b - s) % 2 ^ k) * 2 ^ b := by
  have hm : (2 ^ k - 1) * 2 ^ b < 2 ^ 256 :=
    calc (2 ^ k - 1) * 2 ^ b < 2 ^ k * 2 ^ b := Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := k); omega) (by positivity)
      _ = 2 ^ (k + b) := by rw [pow_add]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [uland_toNat, shiftLeft_toNat D s hs, tn, Nat.mod_eq_of_lt hm, land_mask, shl_field _ _ _ _ hsb hbk]

theorem f_shr (D : UInt256) (s k b : ℕ) (hs : s < 256) (hbk : b + k ≤ 256) :
    (UInt256.land (UInt256.shiftRight D (UInt256.ofNat s)) (UInt256.ofNat ((2 ^ k - 1) * 2 ^ b))).toNat =
      (D.toNat / 2 ^ (s + b) % 2 ^ k) * 2 ^ b := by
  rw [uland_toNat, shiftRight_toNat D s hs, tn, Nat.mod_eq_of_lt (by
    calc (2 ^ k - 1) * 2 ^ b < 2 ^ k * 2 ^ b := Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := k); omega) (by positivity)
      _ = 2 ^ (k + b) := by rw [pow_add]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by omega)), land_mask, Nat.div_div_eq_div_mul, ← pow_add]

theorem f_id (D : UInt256) (k b : ℕ) (hbk : b + k ≤ 256) :
    (UInt256.land D (UInt256.ofNat ((2 ^ k - 1) * 2 ^ b))).toNat = (D.toNat / 2 ^ b % 2 ^ k) * 2 ^ b := by
  rw [uland_toNat, tn, Nat.mod_eq_of_lt (by
    calc (2 ^ k - 1) * 2 ^ b < 2 ^ k * 2 ^ b := Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := k); omega) (by positivity)
      _ = 2 ^ (k + b) := by rw [pow_add]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by omega)), land_mask]

/-- The number of the bytes `a` to `a + n` of a big-endian string. -/
theorem toNat_mid (L : List UInt8) (a n : ℕ) (h : a + n ≤ L.length) :
    Spec.toNat ((L.drop a).take n) = Spec.toNat L / 256 ^ (L.length - a - n) % 256 ^ n := by
  have hL : L = L.take a ++ (L.drop a).take n ++ L.drop (a + n) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hd : (L.drop (a + n)).length = L.length - a - n := by simp; omega
  have hm : ((L.drop a).take n).length = n := by simp; omega
  rw [show Spec.toNat L = _ from congrArg Spec.toNat hL, toNat_app, toNat_app, hd, hm,
    Nat.add_comm _ (Spec.toNat (L.drop (a + n))), Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (by have := toNat_lt (L.drop (a + n)); rwa [hd] at this), Nat.zero_add, Nat.add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := toNat_lt ((L.drop a).take n); rwa [hm] at this)]

/-- `P[8:18]` in its word. -/
theorem wP_toNat {PW : UInt256} {Pb : List UInt8} (h : wb32 PW Pb) :
    (wP PW).toNat = Spec.toNat ((Pb.take 18).drop 8) * 2 ^ 176 := by
  have hl := h.1
  unfold wP
  rw [show (115792089237316195423570889227716603735216337268951367145133607836717993164800 : ℕ) = (2 ^ 80 - 1) * 2 ^ 176 by norm_num,
    f_shl PW 64 80 176 (by norm_num) (by norm_num) (by norm_num), toNat_of_wb32 h, List.drop_take,
    toNat_mid Pb 8 10 (by omega), hl]
  norm_num


section Words
variable {PW D : UInt256} {Pb : List UInt8}

/-- The address words of main, as the model's addresses: shared hypotheses and fields. -/
local macro "words_tac" : tactic => `(tactic| (
  simp only [u_lor, wP_toNat hP, zero_mul, one_mul, Nat.or_zero, Nat.zero_or]
  try ac_rfl))

theorem X_len (hP : wb32 PW Pb) : ((Pb.take 18).drop 8).length = 10 := by
  have := hP.1; simp; omega

theorem wT0_wb32 (hP : wb32 PW Pb) :
    wb32 (wT0 PW D) ((Pb.take 18).drop 8 ++ adrs 0 (D.toNat / 2 ^ 72 % 2 ^ 23) CHAIN 0) := by
  refine wb32_of_toNat (by simp [X_len hP, adrs_length]) ?_
  rw [adrs_or _ (X_len hP) _ _ _ _ _ _ (by norm_num) (by omega) (by norm_num [CHAIN]) (by norm_num) (by norm_num) (by norm_num)]
  unfold wT0
  rw [show (170141163178059628080016879768632819712 : ℕ) = (2 ^ 23 - 1) * 2 ^ 104 by norm_num,
    u_lor, f_shl D 32 23 104 (by norm_num) (by norm_num) (by norm_num), wP_toNat hP]
  simp [CHAIN]

theorem wA0_wb32 (hP : wb32 PW Pb) :
    wb32 (wA0 PW D) ((Pb.take 18).drop 8 ++ adrs 0 (D.toNat / 2 ^ 72 % 2 ^ 23) CHAIN (D.toNat / 2 ^ 64 % 2 ^ 5)) := by
  refine wb32_of_toNat (by simp [X_len hP, adrs_length]) ?_
  rw [adrs_or _ (X_len hP) _ _ _ _ _ _ (by norm_num) (by omega) (by norm_num [CHAIN]) (by omega) (by norm_num) (by norm_num)]
  unfold wA0 wT0
  rw [show (170141163178059628080016879768632819712 : ℕ) = (2 ^ 23 - 1) * 2 ^ 104 by norm_num,
    show (571849066284996100096 : ℕ) = (2 ^ 5 - 1) * 2 ^ 64 by norm_num,
    u_lor, u_lor, f_shl D 32 23 104 (by norm_num) (by norm_num) (by norm_num), f_id D 5 64 (by norm_num), wP_toNat hP]
  simp [CHAIN]

theorem wA1_wb32 (hP : wb32 PW Pb) :
    wb32 (UInt256.lor (UInt256.lor (UInt256.lor (wP PW)
        (UInt256.land (UInt256.shiftLeft D (UInt256.ofNat 27)) (UInt256.ofNat 5316891700730059839944804293870092288)))
        (UInt256.land (UInt256.shiftRight D (UInt256.ofNat 8)) (UInt256.ofNat 571849066284996100096)))
        (UInt256.ofNat 374144419156711147060143317175368453031918731001856))
      ((Pb.take 18).drop 8 ++ adrs 1 (D.toNat / 2 ^ 77 % 2 ^ 18) CHAIN (D.toNat / 2 ^ 72 % 2 ^ 5)) := by
  refine wb32_of_toNat (by simp [X_len hP, adrs_length]) ?_
  rw [adrs_or _ (X_len hP) _ _ _ _ _ _ (by norm_num) (by omega) (by norm_num [CHAIN]) (by omega) (by norm_num) (by norm_num)]
  rw [show (5316891700730059839944804293870092288 : ℕ) = (2 ^ 18 - 1) * 2 ^ 104 by norm_num,
    show (571849066284996100096 : ℕ) = (2 ^ 5 - 1) * 2 ^ 64 by norm_num,
    show (374144419156711147060143317175368453031918731001856 : ℕ) = 1 * 2 ^ 168 by norm_num,
    u_lor, u_lor, u_lor, f_shl D 27 18 104 (by norm_num) (by norm_num) (by norm_num),
    f_shr D 8 5 64 (by norm_num) (by norm_num), wP_toNat hP, lit_toNat _ (by norm_num)]
  simp only [CHAIN, zero_mul, Nat.or_zero, show 104 - 27 = 77 from rfl, show 8 + 64 = 72 from rfl]
  ac_rfl

theorem wT1_wb32 (hP : wb32 PW Pb) :
    wb32 (UInt256.lor (UInt256.lor (wP PW)
        (UInt256.land (UInt256.shiftLeft D (UInt256.ofNat 27)) (UInt256.ofNat 5316891700730059839944804293870092288)))
        (UInt256.ofNat 374144419156711147060301773500396981707105818902528))
      ((Pb.take 18).drop 8 ++ adrs 1 (D.toNat / 2 ^ 77 % 2 ^ 18) TREE 0) := by
  refine wb32_of_toNat (by simp [X_len hP, adrs_length]) ?_
  rw [adrs_or _ (X_len hP) _ _ _ _ _ _ (by norm_num) (by omega) (by norm_num [TREE]) (by norm_num) (by norm_num) (by norm_num)]
  rw [show (5316891700730059839944804293870092288 : ℕ) = (2 ^ 18 - 1) * 2 ^ 104 by norm_num,
    show (374144419156711147060301773500396981707105818902528 : ℕ) = 1 * 2 ^ 168 ||| 2 * 2 ^ 96 by norm_num,
    u_lor, u_lor, f_shl D 27 18 104 (by norm_num) (by norm_num) (by norm_num), wP_toNat hP, lit_toNat _ (by norm_num)]
  simp only [TREE, zero_mul, Nat.or_zero, show 104 - 27 = 77 from rfl]
  ac_rfl

theorem wA2_wb32 (hP : wb32 PW Pb) :
    wb32 (UInt256.lor (UInt256.lor (wP PW)
        (UInt256.land (UInt256.shiftRight D (UInt256.ofNat 13)) (UInt256.ofNat 4835684831714442989273088)))
        (UInt256.ofNat 748288838313422294120286634350736906063837462003712))
      ((Pb.take 18).drop 8 ++ adrs 2 0 CHAIN (D.toNat / 2 ^ 77 % 2 ^ 18)) := by
  refine wb32_of_toNat (by simp [X_len hP, adrs_length]) ?_
  rw [adrs_or _ (X_len hP) _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num [CHAIN]) (by omega) (by norm_num) (by norm_num)]
  rw [show (4835684831714442989273088 : ℕ) = (2 ^ 18 - 1) * 2 ^ 64 by norm_num,
    show (748288838313422294120286634350736906063837462003712 : ℕ) = 2 * 2 ^ 168 by norm_num,
    u_lor, u_lor, f_shr D 13 18 64 (by norm_num) (by norm_num), wP_toNat hP, lit_toNat _ (by norm_num)]
  simp only [CHAIN, zero_mul, Nat.or_zero, show 13 + 64 = 77 from rfl]
  ac_rfl

theorem wT2_wb32 (hP : wb32 PW Pb) :
    wb32 (UInt256.lor (wP PW) (UInt256.ofNat 748288838313422294120445090675765434739024549904384))
      ((Pb.take 18).drop 8 ++ adrs 2 0 TREE 0) := by
  refine wb32_of_toNat (by simp [X_len hP, adrs_length]) ?_
  rw [adrs_or _ (X_len hP) _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num [TREE]) (by norm_num) (by norm_num) (by norm_num)]
  rw [show (748288838313422294120445090675765434739024549904384 : ℕ) = 2 * 2 ^ 168 ||| 2 * 2 ^ 96 by norm_num,
    u_lor, wP_toNat hP, lit_toNat _ (by norm_num)]
  simp only [TREE, zero_mul, Nat.or_zero]
  ac_rfl

end Words


/-! ### The digest -/

theorem frame_hi : wb32 (UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168)
    (FRAME.drop 10) := by unfold wb32 wbyte; decide +kernel

theorem frame_lo : wb32 (UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952)
    (FRAME.take 10 ++ (FRAME.drop 10).take 22) := by unfold wb32 wbyte; decide +kernel

theorem frame_len : FRAME.length = 42 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- What the digest hashes: `R`, `P`, `root`, the frame and the message. -/
theorem dmem_has {PW RW M0W M1W off : UInt256} {cd m : ByteArray} {Pb Rb M0b M1b sig : List UInt8}
    (hP : wb32 PW Pb) (hRt : wb32 RW Rb) (hM0 : wb32 M0W M0b) (hM1 : wb32 M1W M1b)
    (hsig : memHas cd off.toNat sig) (hsl : 18 ≤ sig.length) :
    memHas (dmem PW RW M0W M1W off cd m) 0 (sig.take 18 ++ Pb.take 18 ++ Rb.take 18 ++ FRAME ++ (M0b ++ M1b.take 4)) := by
  have l1 := hP.1; have l2 := hRt.1; have l3 := hM0.1; have l4 := hM1.1
  unfold dmem
  simp only [show (⟨0⟩ : UInt256).toNat = 0 from rfl, show (UInt256.ofNat 18).toNat = 18 from rfl,
    show (UInt256.ofNat 36).toNat = 36 from rfl, show (UInt256.ofNat 54).toNat = 54 from rfl,
    show (UInt256.ofNat 64).toNat = 64 from rfl, show (UInt256.ofNat 96).toNat = 96 from rfl,
    show (UInt256.ofNat 128).toNat = 128 from rfl]
  have hR18 : wrep (uInt256OfByteArray (cd.readBytes off.toNat 32)) (sig.take 18) :=
    wrep_cdl (by simp; omega) (memHas_take hsig 18)
  have hF : FRAME = FRAME.take 10 ++ FRAME.drop 10 := (List.take_append_drop _ _).symm
  rw [← List.append_assoc, memHas_append, memHas_append, memHas_append, memHas_append, memHas_append]
  simp only [List.length_append, List.length_take, frame_len, l1, l2, l3, show min 18 sig.length = 18 by omega]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine memHas_wword_frame (memHas_wword_frame (memHas_wword_frame (memHas_wword_frame (memHas_wword_frame
      (memHas_wword_frame (memHas_wword hR18 _ _) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_ <;> left <;> simp <;> omega
  · refine memHas_wword_frame (memHas_wword_frame (memHas_wword_frame (memHas_wword_frame (memHas_wword_frame
      (memHas_take (memHas_wb32 hP _ _) 18) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_ <;> left <;> simp <;> omega
  · refine memHas_wword_frame (memHas_wword_frame (memHas_wword_frame (memHas_wword_frame
      (memHas_take (memHas_wb32 hRt _ _) 18) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_ <;> left <;> simp <;> omega
  · have k1 : ∀ m' : ByteArray, memHas ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0 m' 54 32) 54 (FRAME.take 10) := fun m' => by
      have := memHas_take (memHas_wb32 frame_lo m' 54) 10
      rwa [List.take_append_of_le_length (by simp [frame_len]), List.take_take, min_self] at this
    rw [hF, memHas_append, show (0 + (18 + min 18 32 + min 18 32) : ℕ) = 54 from rfl,
      show 54 + (FRAME.take 10).length = 64 by simp [frame_len]]
    refine ⟨?_, ?_⟩
    · refine memHas_wword_frame (memHas_wword_frame (memHas_wword_frame (k1 _) _ _ ?_) _ _ ?_) _ _ ?_ <;> left <;> simp [frame_len]
    · refine memHas_wword_frame (memHas_wword_frame (memHas_wb32 frame_hi _ _) _ _ ?_) _ _ ?_ <;> left <;> simp [frame_len]
  · exact memHas_wword_frame (memHas_wb32 hM0 _ _) _ _ (by left; simp [l3])
  · exact memHas_take (memHas_wb32 hM1 _ _) 4


/-- The fields of the digest, from its number. -/
theorem digest_bits (d : List UInt8) (hd : d.length = 32) : Spec.toNat (d.take 20) = Spec.toNat d / 2 ^ 96 := by
  have := toNat_mid d 0 20 (by omega)
  rw [List.drop_zero, hd] at this
  rw [this, show 256 ^ (32 - 0 - 20) = 2 ^ 96 by norm_num]
  apply Nat.mod_eq_of_lt
  · have := toNat_lt d; rw [hd] at this
    calc Spec.toNat d / 2 ^ 96 < 2 ^ 160 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; calc Spec.toNat d < 256 ^ 32 := this
            _ = 2 ^ 160 * 2 ^ 96 := by norm_num
      _ = 256 ^ 20 := by norm_num

theorem digest_index (d : List UInt8) (hd : d.length = 32) :
    Spec.toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5 =
      (Spec.toNat d / 2 ^ 72 % 2 ^ 23) * 32 + Spec.toNat d / 2 ^ 64 % 32 := by
  rw [toNat_mid d 20 3 (by omega), ← toNat_byte d 23 (by omega), hd]
  norm_num
  try rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_mod_of_dvd _ (by norm_num)]

theorem position0 (dv : ℕ) : position ((dv / 2 ^ 72 % 2 ^ 23) * 32 + dv / 2 ^ 64 % 32) 0 =
    (dv / 2 ^ 72 % 2 ^ 23, dv / 2 ^ 64 % 2 ^ 5) := by
  simp only [position, LAYERS]; norm_num; omega

theorem position1 (dv : ℕ) : position ((dv / 2 ^ 72 % 2 ^ 23) * 32 + dv / 2 ^ 64 % 32) 1 =
    (dv / 2 ^ 77 % 2 ^ 18, dv / 2 ^ 72 % 2 ^ 5) := by
  have h1 : dv / 2 ^ 77 = dv / 2 ^ 72 / 32 := by rw [Nat.div_div_eq_div_mul]; norm_num
  simp only [position, LAYERS]; norm_num; norm_num at h1; omega

theorem position2 (dv : ℕ) : position ((dv / 2 ^ 72 % 2 ^ 23) * 32 + dv / 2 ^ 64 % 32) 2 =
    (0, dv / 2 ^ 77 % 2 ^ 18) := by
  have h1 : dv / 2 ^ 77 = dv / 2 ^ 72 / 32 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have h2 : ((dv / 2 ^ 72 % 2 ^ 23) * 32 + dv / 2 ^ 64 % 32) / 1024 = dv / 2 ^ 77 % 2 ^ 18 := by
    rw [h1]
    generalize dv / 2 ^ 72 = f
    generalize dv / 2 ^ 64 = h
    have : f % 2 ^ 23 / 32 = f / 32 % 2 ^ 18 := by
      rw [show (2 : ℕ) ^ 23 = 32 * 2 ^ 18 by norm_num, Nat.mod_mul_right_div_self]
    rw [← this]; omega
  simp only [position, LAYERS]; norm_num at h2 ⊢; rw [h2]; constructor <;> omega

theorem zip_self' {α : Type} : ∀ l : List α, l.zip l = l.map fun x ↦ (x, x)
  | [] => rfl
  | x :: l => by simp [zip_self' l]

/-- The `c`-th FORS index of the digest. -/
theorem digest_idx (dv c : ℕ) (hc : c < 16) :
    dv / 2 ^ 96 / 2 ^ (160 - A * (c + 1)) % 2 ^ A = dv / 2 ^ (246 - 10 * c) % 1024 := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 96 + (160 - A * (c + 1)) = 246 - 10 * c by unfold A; omega]; rfl

/-- `forsPkFromSig` as the hash of the 16 roots. -/
theorem forsPk_eq (P : Bytes) (tree leaf : ℕ) (f : ℕ → ℕ) (sigF : Bytes) (hl : sigF.length = 3168) :
    Pure.forsPkFromSigP P tree leaf ((List.range 16).map f) sigF =
      Pure.thP P (adrs 0 tree FORS_ROOTS leaf)
        ((List.range 16).flatMap fun c ↦ Pure.forsRootP P tree leaf (f c) ((sigF.drop (198 * c)).take 198) c) := by
  unfold Pure.forsPkFromSigP
  rw [show (A + 1) * Spec.N = 197 + 1 from rfl, Chunks.chunks_eq 197 16 _ (by rw [hl]), List.zip_map, zip_self',
    List.map_map, zipIdx_map_range, List.map_map, List.flatMap_def]
  rfl

theorem flatMap_range_succ {β : Type} (g : ℕ → List β) (c : ℕ) :
    (List.range (c + 1)).flatMap g = (List.range c).flatMap g ++ g c := by
  rw [List.range_succ, List.flatMap_append]; simp


/-! ### Main: the 16 calls of `fors` -/

set_option maxRecDepth 2000000 in
theorem fpc_valid (c : ℕ) (h : c ≤ 15) : (D_J leanSphincsBytecode 0).contains (UInt256.ofNat (fpc c)) = true := by
  interval_cases c <;> exact leanSphincsJumpdest rfl rfl

theorem tc_toNat (c : ℕ) (hc : c ≤ 15) (D : UInt256) :
    (tc c D).toNat = c * 1024 + D.toNat / 2 ^ (246 - 10 * c) % 1024 := by
  unfold tc
  rw [show (1023 : ℕ) = (2 ^ 10 - 1) * 2 ^ 0 by norm_num, u_lor, lit_toNat _ (by omega),
    f_shr D _ 10 0 (by omega) (by norm_num), Nat.add_zero, pow_zero, Nat.mul_one]
  exact or_add (n := 10) (by omega) (by omega)

theorem t0_toNat (D : UInt256) :
    (UInt256.shiftRight D (UInt256.ofNat 246)).toNat = 0 * 1024 + D.toNat / 2 ^ (246 - 10 * 0) % 1024 := by
  rw [shiftRight_toNat D 246 (by norm_num)]
  have := toNat_lt_256pow D
  have : D.toNat / 2 ^ 246 < 1024 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; calc D.toNat < 2 ^ 256 := this
      _ = 1024 * 2 ^ 246 := by norm_num
  simp; omega

/-- The root of FORS tree `c` of the signature. -/
def mroot (P : Bytes) (tree leaf dv : ℕ) (sigF : Bytes) (c : ℕ) : Bytes :=
  Pure.forsRootP P tree leaf (dv / 2 ^ (246 - 10 * c) % 1024) ((sigF.drop (198 * c)).take 198) c

theorem off_toNat {off : UInt256} {cd : ByteArray} (n : ℕ) (hn : off.toNat + n ≤ cd.size) (hcds : cd.size < 2 ^ 256) :
    (off + UInt256.ofNat n).toNat = off.toNat + n := by
  rw [uadd_toNat, tn, Nat.mod_eq_of_lt (show n < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show off.toNat + n < UInt256.size by unfold UInt256.size; omega)]

section MainFors
variable {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap} {rdata : ByteArray}
  {P sigF : Bytes} {tree leaf : ℕ} {D fb off : UInt256}

/-- One call of `fors` from main: its root, and the memory main keeps. -/
theorem fors_call (c : ℕ) (hc : c ≤ 15) {t q ret : UInt256} {Rs : List UInt256} {m : ByteArray} {aw : UInt256}
    {k C : ℕ} {B : Bytes}
    (hR : Rs.length + 16 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true) (hP : P.length = 18)
    (hl : sigF.length = 3168) (hsig : memHas ee.calldata (off.toNat + 18) sigF)
    (hpsz : off.toNat + 18 + 3168 ≤ ee.calldata.size) (hcds : ee.calldata.size < 2 ^ 256)
    (ht : t.toNat = c * 1024 + D.toNat / 2 ^ (246 - 10 * c) % 1024) (hq : q.toNat = off.toNat + 18 + 198 * c)
    (hm0 : memHas m 0 (P.take 8)) (hm96 : memHas m 96 B) (hbase : wb32 fb (P.drop 8 ++ adrs 0 tree FORS_TREE leaf))
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (t :: fb :: q :: ret :: Rs) m aw rdata σ k C) :
    ∃ w m' aw k C, RD fork leanSphincsBytecode ee g s0 ret (w :: Rs) m' aw rdata σ k C ∧
      wrep w (mroot P tree leaf D.toNat sigF c) ∧ memHas m' 0 (P.take 8) ∧ memHas m' 96 B := by
  have hs : memHas ee.calldata q.toNat ((sigF.drop (198 * c)).take 198) := by
    rw [hq, show off.toNat + 18 + 198 * c = off.toNat + 18 + 198 * c from rfl]
    exact memHas_take (memHas_drop hsig _ (by omega)) 198
  obtain ⟨w, m', aw', k', C', r, hw, h0, hF⟩ := fors_spec (opening := (sigF.drop (198 * c)).take 198)
    (s := D.toNat / 2 ^ (246 - 10 * c) % 1024) (c := c) hR hret hP (by simp [hl]; omega) hs
    (by rw [hq]; omega) hcds ht (Nat.mod_lt _ (by norm_num)) (by omega) hm0 hbase h
  exact ⟨w, m', aw', k', C', r, hw, h0, memHas_congr (fun j hj _ => hF j (by omega)) hm96⟩

theorem mroot_length (hl : sigF.length = 3168) (c : ℕ) (hc : c ≤ 15) :
    (mroot P tree leaf D.toNat sigF c).length = 18 := by
  unfold mroot
  rw [forsRoot_eq _ _ _ _ _ _ (by simp [hl]; omega), fval, Pure.forsNodeP, thP_length]

theorem flat_length (hl : sigF.length = 3168) (c : ℕ) (hc : c ≤ 16) :
    ((List.range c).flatMap (mroot P tree leaf D.toNat sigF)).length = 18 * c := by
  induction c with
  | zero => simp
  | succ c ih => rw [flatMap_range_succ, List.length_append, ih (by omega), mroot_length hl c (by omega)]; ring

set_option maxHeartbeats 1000000 in
/-- The 16 calls of `fors`: main returns from the last with root 15 and the 15 others in its buffer. -/
theorem fors_loop {A : Bytes} (hA : A.length = 22) {ret : UInt256} {Rr : List UInt256}
    (hR : Rr.length + 30 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true) (hP : P.length = 18)
    (hl : sigF.length = 3168) (hsig : memHas ee.calldata (off.toNat + 18) sigF)
    (hpsz : off.toNat + 18 + 3168 ≤ ee.calldata.size) (hcds : ee.calldata.size < 2 ^ 256)
    (hbase : wb32 fb (P.drop 8 ++ adrs 0 tree FORS_TREE leaf)) {m : ByteArray} {aw : UInt256} {k C : ℕ}
    (hm0 : memHas m 0 (P.take 8)) (hm96 : memHas m 96 (P ++ A))
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 169)
      (UInt256.shiftRight D (UInt256.ofNat 246) :: fb :: (off + UInt256.ofNat 18) :: UInt256.ofNat 10818 :: off ::
        UInt256.ofNat 2988 :: UInt256.ofNat 1023 :: fb :: D :: ret :: Rr) m aw rdata σ k C) :
    ∃ w m' aw k C, RD fork leanSphincsBytecode ee g s0 ret (w :: Rr) m' aw rdata σ k C ∧
      wrep w (mroot P tree leaf D.toNat sigF 15) ∧ memHas m' 0 (P.take 8) ∧
      memHas m' 96 (P ++ A ++ (List.range 15).flatMap (mroot P tree leaf D.toNat sigF)) := by
  have hPA : (P ++ A).length = 40 := by simp [hP, hA]
  -- storing root `c` after the others
  have store : ∀ c ≤ 14, ∀ (w : UInt256) (m : ByteArray), wrep w (mroot P tree leaf D.toNat sigF c) →
      memHas m 0 (P.take 8) → memHas m 96 (P ++ A ++ (List.range c).flatMap (mroot P tree leaf D.toNat sigF)) →
      memHas (w.toByteArray.write 0 m (UInt256.ofNat (136 + 18 * c)).toNat 32) 0 (P.take 8) ∧
      memHas (w.toByteArray.write 0 m (UInt256.ofNat (136 + 18 * c)).toNat 32) 96
        (P ++ A ++ (List.range (c + 1)).flatMap (mroot P tree leaf D.toNat sigF)) := by
    intro c hc w m hw h0 h96
    have e : (UInt256.ofNat (136 + 18 * c)).toNat = 136 + 18 * c := lit_toNat _ (by omega)
    have hfl := flat_length (P := P) (tree := tree) (leaf := leaf) (D := D) hl c (by omega)
    rw [e]
    refine ⟨memHas_wword_frame h0 _ _ (by left; simp [hP]; omega), ?_⟩
    rw [flatMap_range_succ, ← List.append_assoc, memHas_append]
    refine ⟨memHas_wword_frame h96 _ _ (by left; simp only [List.length_append, hfl, hPA]; omega), ?_⟩
    rw [List.length_append, hPA, hfl, show 96 + (40 + 18 * c) = 136 + 18 * c by ring]
    exact memHas_wword hw _ _
  have loop : ∀ c ≤ 14, ∃ w m' aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat (fpc c))
      (w :: off :: UInt256.ofNat 2988 :: UInt256.ofNat 1023 :: fb :: D :: ret :: Rr) m' aw rdata σ k C ∧
      wrep w (mroot P tree leaf D.toNat sigF c) ∧ memHas m' 0 (P.take 8) ∧
      memHas m' 96 (P ++ A ++ (List.range c).flatMap (mroot P tree leaf D.toNat sigF)) := by
    intro c hc
    induction c with
    | zero =>
      have := fors_call (B := P ++ A) 0 (by omega) (by simp; omega) (fpc_valid 0 (by omega)) hP hl hsig hpsz hcds
        (t0_toNat D) (by rw [off_toNat 18 (by omega) hcds]) hm0 hm96 hbase h
      simpa using this
    | succ c ih =>
      obtain ⟨w, m1, aw1, k1, C1, r1, hw, h0, h96⟩ := ih (by omega)
      obtain ⟨_, _, _, r2⟩ := fors_block (c + 1) (by omega) hc (by simp; omega) r1
      obtain ⟨s0', s96⟩ := store c (by omega) w m1 hw h0 h96
      exact fors_call (c + 1) (by omega) (by simp; omega) (fpc_valid _ (by omega)) hP hl hsig hpsz hcds
        (tc_toNat _ (by omega) D) (by rw [off_toNat _ (by omega) hcds]; ring) s0' s96 hbase r2
  obtain ⟨w, m1, aw1, k1, C1, r1, hw, h0, h96⟩ := loop 14 le_rfl
  obtain ⟨_, _, _, r2⟩ := fors_block15 (by simp; omega) r1
  obtain ⟨s0', s96⟩ := store 14 le_rfl w m1 hw h0 h96
  exact fors_call 15 le_rfl (by omega) hret hP hl hsig hpsz hcds (tc_toNat _ (by omega) D)
    (by rw [off_toNat _ (by omega) hcds]) s0' s96 hbase r2

set_option maxHeartbeats 1000000 in
/-- **One layer of the hypertree** in main: `wots`, the block after it and a path of height `L`. -/
theorem layer_spec (L : ℕ) (hL1 : 1 ≤ L) (hL : L ≤ 18) {pathpc : ℕ} {index layer tr lf : ℕ}
    (hpos : position index layer = (tr, lf)) {M sigL : Bytes} {Mw p base ret idx q pbase ret2 : UInt256}
    {R Rs2 : List UInt256} {m : ByteArray} {aw : UInt256} {k C : ℕ}
    (hR : R.length + 32 ≤ 1024) (hret : (D_J leanSphincsBytecode 0).contains ret = true) (hP : P.length = 18)
    (hsl : sigL.length = 652 + 18 * L) (hsig : memHas ee.calldata p.toNat sigL)
    (hpsz : p.toNat + 652 + 18 * L ≤ ee.calldata.size) (hcds : ee.calldata.size < 2 ^ 256)
    (hm0 : memHas m 0 (P.take 8)) (hm96 : memHas m 96 (P.take 8))
    (hbase : wb32 base (P.drop 8 ++ adrs layer tr CHAIN lf)) (hM : wrep Mw M)
    (hpbase : wb32 pbase (P.drop 8 ++ adrs layer tr TREE)) (hidx : idx.toNat = lf) (hlf : lf < 2 ^ L)
    (hq : q.toNat = p.toNat + 652)
    (hcont : ∀ w m' aw k C, RD fork leanSphincsBytecode ee g s0 ret (w :: R) m' aw rdata σ k C →
      ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat pathpc) (w :: idx :: q :: pbase :: ret2 :: Rs2) m' aw rdata σ k C)
    (hpath : ∀ v m' aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat pathpc) (v :: idx :: q :: pbase :: ret2 :: Rs2) m' aw rdata σ k C →
      ∃ aw k C, RD fork leanSphincsBytecode ee g s0 ret2
        (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (proot L idx pbase q ee.calldata m' v) :: Rs2)
        (proot L idx pbase q ee.calldata m' v) aw rdata σ k C)
    (hrun : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (Mw :: p :: base :: ret :: R) m aw rdata σ k C) :
    (Pure.verifyLayerP P index layer M sigL = none ∧ RDret fork leanSphincsBytecode g s0 σ (Call.output false)) ∨
    ∃ pk, Pure.verifyLayerP P index layer M sigL = some pk ∧
      ∃ w m' aw k C, RD fork leanSphincsBytecode ee g s0 ret2 (w :: Rs2) m' aw rdata σ k C ∧ wrep w pk ∧
        memHas m' 0 (P.take 8) ∧ memHas m' 96 (P.take 8) := by
  have hw652 : memHas ee.calldata p.toNat (sigL.take 652) := memHas_take hsig 652
  rcases wots_spec (layer := layer) (tree := tr) (leaf := lf) hR hret hP (by simp [hsl]) hw652 (by omega) hcds
    hm0 hm96 hbase hM hrun with ⟨hn, hr⟩ | ⟨pk, hpk, w, m1, aw1, k1, C1, r1, hw, h0, h96, -⟩
  · left
    refine ⟨?_, hr⟩
    simp [Pure.verifyLayerP, hpos, show 4 + V * Spec.N = 652 from rfl, hn]
  · right
    obtain ⟨_, _, _, r2⟩ := hcont _ _ _ _ _ r1
    obtain ⟨_, _, _, r3⟩ := hpath _ _ _ _ _ r2
    have hauth : memHas ee.calldata q.toNat (sigL.drop 652) := by
      rw [hq]; exact memHas_drop hsig _ (by omega)
    obtain ⟨f0, fv, fF⟩ := path_sem (auth := sigL.drop 652) (pk := pk) (layer := layer) (tree := tr) hP L hL1 hL
      (by simp [hsl]) hauth (by rw [hq]; simp [hsl] at *; omega) hcds (by rw [hidx]; exact hlf) h0 hw hpbase
    refine ⟨Pure.climbP (Pure.treeNodeP P layer tr) pk lf (chunks (sigL.drop 652) Spec.N), ?_, _, _, _, _, _, r3, ?_, f0, memHas_congr (fun j hj _ => fF j (by simp at *; omega)) h96⟩
    · simp [Pure.verifyLayerP, hpos, show 4 + V * Spec.N = 652 from rfl, hpk]
    · rw [hidx] at fv; exact fv

end MainFors


/-! ### Main: the verdict -/

theorem output_bool (b : Bool) (mem : ByteArray) :
    ((UInt256.fromBool b).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat
      (UInt256.ofNat 32).toNat = Call.output b := by
  have hv : (UInt256.fromBool b) = UInt256.ofNat (if b then 1 else 0) := by cases b <;> decide
  apply byteArray_ext_mb (by rw [readWithPadding_size]; cases b <;> rfl)
  intro j hj
  rw [readWithPadding_size, show (UInt256.ofNat 32).toNat = 32 from rfl] at hj
  rw [mb_readWithPadding, show (UInt256.ofNat 32).toNat = 32 from rfl, if_pos hj, show (⟨0⟩ : UInt256).toNat = 0 from rfl,
    Nat.zero_add, mb_wword, if_pos (by omega), Nat.sub_zero, hv, wbyte_ofNat _ _ (by split <;> norm_num)]
  unfold Call.output
  cases b <;> simp only [mb, Bool.false_eq_true, if_false, if_true] <;> interval_cases j <;> rfl

theorem land_fromBool (a b : Bool) : UInt256.land (UInt256.fromBool a) (UInt256.fromBool b) = UInt256.fromBool (a && b) := by
  cases a <;> cases b <;> decide

theorem toNat_eq_zero_iff (L : List UInt8) : Spec.toNat L = 0 ↔ Call.zeros L = true := by
  induction L with
  | nil => simp [Spec.toNat, Call.zeros]
  | cons b L ih =>
    have e : Spec.toNat (b :: L) = b.toNat * 256 ^ L.length + Spec.toNat L := by
      rw [show b :: L = [b] ++ L from rfl, toNat_app]; simp [Spec.toNat]
    rw [e]
    simp only [Call.zeros, List.all_cons, Bool.and_eq_true, beq_iff_eq] at ih ⊢
    rw [← ih]
    constructor
    · intro h
      have h1 : b.toNat * 256 ^ L.length = 0 := by omega
      refine ⟨?_, by omega⟩
      rcases Nat.mul_eq_zero.mp h1 with h2 | h2
      · exact UInt8.toNat_inj.mp (by simpa using h2)
      · exact absurd h2 (by positivity)
    · rintro ⟨rfl, h⟩; simp [h]

theorem toNat_inj {L1 L2 : List UInt8} (hl : L1.length = L2.length) (h : Spec.toNat L1 = Spec.toNat L2) : L1 = L2 := by
  apply List.ext_getElem hl
  intro j h1 h2
  have e1 := toNat_byte L1 j h1
  have e2 := toNat_byte L2 j h2
  rw [h, hl, e2] at e1
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e1
  exact (UInt8.toNat_inj.mp e1).symm

theorem toNat_split (L : List UInt8) (n : ℕ) (hn : n ≤ L.length) :
    Spec.toNat L = Spec.toNat (L.take n) * 256 ^ (L.length - n) + Spec.toNat (L.drop n) := by
  conv_lhs => rw [← List.take_append_drop n L]
  rw [toNat_app, List.length_drop]

set_option maxHeartbeats 1000000 in
/-- **The verdict**: the root against `root`, and the bytes that must be zero. -/
theorem verdict {w PW RW M1W : UInt256} {M2 Pb Rb M1b : List UInt8} (hw : wrep w M2) (hP : wb32 PW Pb)
    (hRt : wb32 RW Rb) (hM1 : wb32 M1W M1b) :
    UInt256.land (UInt256.eq (UInt256.land w (UInt256.ofNat 115792089237316195423570985008687907853269979473343705504629955477416800419840)) RW)
      (UInt256.isZero (UInt256.lor (UInt256.shiftLeft PW (UInt256.ofNat 144)) (UInt256.shiftLeft M1W (UInt256.ofNat 32)))) =
    UInt256.fromBool (Call.zeros (Pb.drop 18) && Call.zeros (Rb.drop 18) && Call.zeros (M1b.drop 4) && (M2 == Rb.take 18)) := by
  have l1 := hP.1; have l2 := hRt.1; have l3 := hM1.1; have l4 := wrep_len hw
  -- the root
  have hw18 : w.toNat / 2 ^ 112 = Spec.toNat M2 := by
    have := toNat_div_eq w M2 18 (by norm_num) (by omega) (fun j hj => by
      have e := hw.2 j hj; rw [← e, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (wbyte_lt w j)])
    rwa [List.take_of_length_le (by omega), show 256 ^ (32 - 18) = 2 ^ 112 by norm_num] at this
  have hM2 : Spec.toNat M2 < 2 ^ 144 := by have := toNat_lt M2; rw [l4] at this; norm_num at this ⊢; omega
  have hland : (UInt256.land w (UInt256.ofNat 115792089237316195423570985008687907853269979473343705504629955477416800419840)).toNat =
      Spec.toNat M2 * 2 ^ 112 := by
    rw [show (115792089237316195423570985008687907853269979473343705504629955477416800419840 : ℕ) = (2 ^ 144 - 1) * 2 ^ 112 by norm_num,
      f_id w 144 112 (by norm_num), hw18, Nat.mod_eq_of_lt hM2]
  have hR := toNat_split Rb 18 (by omega)
  rw [l2, ← toNat_of_wb32 hRt] at hR
  have hRd : Spec.toNat (Rb.drop 18) < 2 ^ 112 := by
    have := toNat_lt (Rb.drop 18); simp [l2] at this; norm_num at this ⊢; omega
  have hb1 : decide (UInt256.land w (UInt256.ofNat 115792089237316195423570985008687907853269979473343705504629955477416800419840) = RW) =
      (Call.zeros (Rb.drop 18) && (M2 == Rb.take 18)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, beq_iff_eq, ← toNat_eq_zero_iff]
    constructor
    · intro h
      have h' := congrArg UInt256.toNat h
      rw [hland, hR] at h'
      norm_num at h'
      have : Spec.toNat (Rb.drop 18) = 0 := by omega
      refine ⟨this, toNat_inj (by simp; omega) (by omega)⟩
    · rintro ⟨h0, rfl⟩
      apply u256_ext
      rw [hland, hR, h0]; norm_num
  -- the bytes after `P` and `m1`
  have hP' := toNat_split Pb 18 (by omega)
  rw [l1, ← toNat_of_wb32 hP] at hP'
  have hM' := toNat_split M1b 4 (by omega)
  rw [l3, ← toNat_of_wb32 hM1] at hM'
  have hPd : Spec.toNat (Pb.drop 18) < 2 ^ 112 := by
    have := toNat_lt (Pb.drop 18); simp [l1] at this; norm_num at this ⊢; omega
  have hMd : Spec.toNat (M1b.drop 4) < 2 ^ 224 := by
    have := toNat_lt (M1b.drop 4); simp [l3] at this; norm_num at this ⊢; omega
  have hb2 : UInt256.eq0 (UInt256.lor (UInt256.shiftLeft PW (UInt256.ofNat 144)) (UInt256.shiftLeft M1W (UInt256.ofNat 32))) =
      (Call.zeros (Pb.drop 18) && Call.zeros (M1b.drop 4)) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, ← toNat_eq_zero_iff, ← toNat_eq_zero_iff]
    unfold UInt256.eq0
    rw [beq_iff_eq]
    have e1 : (UInt256.shiftLeft PW (UInt256.ofNat 144)).toNat = Spec.toNat (Pb.drop 18) * 2 ^ 144 := by
      rw [shiftLeft_toNat PW 144 (by norm_num), hP']; norm_num; omega
    have e2 : (UInt256.shiftLeft M1W (UInt256.ofNat 32)).toNat = Spec.toNat (M1b.drop 4) * 2 ^ 32 := by
      rw [shiftLeft_toNat M1W 32 (by norm_num), hM']; norm_num; omega
    constructor
    · intro h
      have h' := congrArg UInt256.toNat h
      rw [u_lor, e1, e2, show (⟨0⟩ : UInt256).toNat = 0 from rfl, Nat.or_eq_zero_iff] at h'
      omega
    · rintro ⟨h1, h2⟩
      apply u256_ext
      rw [u_lor, e1, e2, h1, h2]; rfl
  unfold UInt256.eq UInt256.isZero
  rw [land_fromBool, hb1, hb2]
  congr 1
  cases Call.zeros (Pb.drop 18) <;> cases Call.zeros (Rb.drop 18) <;> cases Call.zeros (M1b.drop 4) <;> simp


/-! ### Main: the model's side -/

theorem verifyP_eq (Pm Rt m sig : Bytes) (hPm : Pm.length = 18) (hRt : Rt.length = 18) (hm : m.length = 36)
    (hs : sig.length = 5646) (index : ℕ) (idxs : List ℕ) (hdg : Pure.digestP (sig.take 18) Pm Rt m = (index, idxs)) :
    Pure.verifyP (Pm ++ Rt) m sig =
      match Pure.verifyLayerP Pm index 0 (Pure.forsPkFromSigP Pm (position index 0).1 (position index 0).2 idxs
          ((sig.drop 18).take 3168)) ((sig.drop 3186).take 742) with
      | none => false
      | some M =>
        match Pure.verifyLayerP Pm index 1 M (((sig.drop 3186).drop 742).take 742) with
        | none => false
        | some M =>
          match Pure.verifyLayerP Pm index 2 M (((sig.drop 3186).drop 742).drop 742) with
          | none => false
          | some M => M == Rt := by
  have h1 : (Pm ++ Rt).take 18 = Pm := by rw [List.take_append_of_le_length (by omega)]; simp [hPm]
  have h2 : (Pm ++ Rt).drop 18 = Rt := by rw [List.drop_append_of_le_length (by omega)]; simp [hPm]
  unfold Pure.verifyP
  rw [if_neg (by simp [hPm, hRt, hm, hs, Spec.N, MSG_LEN, SIG, LAYERS, K, A, V])]
  simp only [show Spec.N = 18 from rfl, h1, h2, hdg, show K * (A + 1) * 18 = 3168 from rfl,
    show 18 + 3168 = 3186 from rfl, show 4 + V * 18 + 5 * 18 = 742 from rfl]
  cases Pure.verifyLayerP Pm index 0 (Pure.forsPkFromSigP Pm (position index 0).1 (position index 0).2 idxs
      ((sig.drop 18).take 3168)) ((sig.drop 3186).take 742) with
  | none => rfl
  | some M =>
    dsimp only
    cases Pure.verifyLayerP Pm index 1 M (((sig.drop 3186).drop 742).take 742) with
    | none => rfl
    | some M =>
      dsimp only
      cases Pure.verifyLayerP Pm index 2 M (((sig.drop 3186).drop 742).drop 742) with
      | none => rfl
      | some M => rfl


theorem sub5646_eq (w : UInt256) : UInt256.sub (UInt256.ofNat 5646) w = UInt256.ofNat 0 ↔ w.toNat = 5646 := by
  constructor
  · intro h
    have := congrArg (fun u : UInt256 => u.val) h
    simp only [UInt256.sub] at this
    have h' : (UInt256.ofNat 5646).val = w.val := sub_eq_zero.mp (by rw [this]; rfl)
    have := congrArg Fin.val h'
    exact this.symm.trans rfl
  · intro h
    have hw : w = UInt256.ofNat 5646 := by
      apply u256_inj; rw [h]; rfl
    subst hw
    show (⟨_ - _⟩ : UInt256) = _
    rw [sub_self]; rfl

theorem idx_toNat (D : UInt256) (s k : ℕ) (hs : s < 256) (hk : k ≤ 32) :
    (UInt256.land (UInt256.shiftRight D (UInt256.ofNat s)) (UInt256.ofNat (2 ^ k - 1))).toNat = D.toNat / 2 ^ s % 2 ^ k := by
  have := f_shr D s k 0 hs (by omega)
  simpa using this

set_option maxHeartbeats 4000000 in
/-- **Main**: from pc 10469 with the arguments the run returns the verdict of the model. -/
theorem main_spec {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap} {mem rdata : ByteArray}
    {aw : UInt256} {k C : ℕ} {PW RW M0W M1W off len : UInt256} {Pb Rb M0b M1b sig : List UInt8} {R : List UInt256}
    (hR : R.length + 100 ≤ 1024) (hP : wb32 PW Pb) (hRt : wb32 RW Rb) (hM0 : wb32 M0W M0b) (hM1 : wb32 M1W M1b)
    (hsl : sig.length = len.toNat) (hsig : memHas ee.calldata off.toNat sig)
    (hsz : off.toNat + len.toNat ≤ ee.calldata.size) (hcds : ee.calldata.size < 2 ^ 256)
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 10469) (PW :: RW :: M0W :: M1W :: off :: len :: R) mem aw rdata σ k C) :
    RDret fork leanSphincsBytecode g s0 σ (Call.output (Call.zeros (Pb.drop 18) && Call.zeros (Rb.drop 18) &&
      Call.zeros (M1b.drop 4) && Pure.verifyP (Pb.take 18 ++ Rb.take 18) (M0b ++ M1b.take 4) sig)) := by
  have l1 := hP.1; have l2 := hRt.1; have l3 := hM0.1; have l4 := hM1.1
  by_cases hl : len.toNat = 5646
  swap
  · have hc : UInt256.sub (UInt256.ofNat 5646) len ≠ UInt256.ofNat 0 := fun e => hl ((sub5646_eq len).mp e)
    obtain ⟨_, _, _, r1⟩ := leanSphincs_block_10469_taken_packed (by simp; omega) hc h
    have r2 := leanSphincs_block_8848 (by simp [leanSphincs_block_10469_taken_stack]; omega) r1
    rw [output_false] at r2
    have hv : Pure.verifyP (Pb.take 18 ++ Rb.take 18) (M0b ++ M1b.take 4) sig = false := by
      unfold Pure.verifyP
      rw [if_pos (Or.inr (Or.inr (by rw [hsl]; exact hl)))]
    rw [hv, Bool.and_false]; exact r2
  have hc : UInt256.sub (UInt256.ofNat 5646) len = UInt256.ofNat 0 := (sub5646_eq len).mpr hl
  rw [hl] at hsl hsz
  obtain ⟨_, _, _, r0⟩ := main_start (by omega) hc h
  -- the digest
  have hdm := dmem_has (m := mem) hP hRt hM0 hM1 hsig (by omega)
  have hDn := kec_toNat (a := ⟨0⟩) (n := UInt256.ofNat 132) hdm (by
    simp only [List.length_append, List.length_take, l1, l2, l3, l4, frame_len, hsl]; rfl)
  have hdbl : (Ethereum.KEC ⟨(sig.take 18 ++ Pb.take 18 ++ Rb.take 18 ++ FRAME ++ (M0b ++ M1b.take 4)).toArray⟩).toList.length = 32 := by
    rw [EVM.byteArray_toList_eq_data, Array.length_toList, ByteArray.size_data, Reasoning.Theory.keccak_size]
  have hDn' : (dword PW RW M0W M1W off ee.calldata mem).toNat = _ := hDn
  generalize dword PW RW M0W M1W off ee.calldata mem = D at r0 hDn'
  generalize hdb : (Ethereum.KEC ⟨(sig.take 18 ++ Pb.take 18 ++ Rb.take 18 ++ FRAME ++ (M0b ++ M1b.take 4)).toArray⟩).toList = db at hdbl hDn'
  have hdg : Pure.digestP (sig.take 18) (Pb.take 18) (Rb.take 18) (M0b ++ M1b.take 4) =
      ((D.toNat / 2 ^ 72 % 2 ^ 23) * 32 + D.toNat / 2 ^ 64 % 32,
        (List.range 16).map fun c ↦ D.toNat / 2 ^ (246 - 10 * c) % 1024) := by
    unfold Pure.digestP
    simp only [hdb]
    rw [digest_bits db hdbl, digest_index db hdbl, ← hDn']
    congr 1
    apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    exact digest_idx _ c hc
  have hPm : (Pb.take 18).length = 18 := by simp; omega
  rw [verifyP_eq (Pb.take 18) (Rb.take 18) (M0b ++ M1b.take 4) sig hPm (by simp; omega) (by simp; omega) hsl _ _ hdg,
    position0]
  -- the memory after the start
  have hwA0 := wA0_wb32 (D := D) hP
  have hFR := wb32_type hPm hwA0 4 (by norm_num)
  have hFT := wb32_type hPm hwA0 3 (by norm_num)
  have hP8 : ∀ (m : ByteArray) (a : ℕ), memHas (PW.toByteArray.write 0 m a 32) a ((Pb.take 18).take 8) := by
    intro m a
    have := memHas_take (memHas_wb32 hP m a) 8
    rw [List.take_take, show min 8 18 = 8 from rfl]; exact this
  have h00 : memHas ((UInt256.lor (wA0 PW D) (UInt256.ofNat (4 * 2 ^ 96))).toByteArray.write 0
      (PW.toByteArray.write 0 (PW.toByteArray.write 0 (dmem PW RW M0W M1W off ee.calldata mem) (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 104).toNat 32) 0 ((Pb.take 18).take 8) := by
    refine memHas_wword_frame (memHas_wword_frame (hP8 _ _) _ _ ?_) _ _ ?_ <;> left <;>
      simp only [List.length_take, hPm, show (UInt256.ofNat 96).toNat = 96 from rfl,
        show (UInt256.ofNat 104).toNat = 104 from rfl, show (⟨0⟩ : UInt256).toNat = 0 from rfl] <;> omega
  have h096 : memHas ((UInt256.lor (wA0 PW D) (UInt256.ofNat (4 * 2 ^ 96))).toByteArray.write 0
      (PW.toByteArray.write 0 (PW.toByteArray.write 0 (dmem PW RW M0W M1W off ee.calldata mem) (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 104).toNat 32) 96
      (Pb.take 18 ++ adrs 0 (D.toNat / 2 ^ 72 % 2 ^ 23) FORS_ROOTS (D.toNat / 2 ^ 64 % 2 ^ 5)) := by
    refine memHas_P_adrs hPm (memHas_wword_frame (hP8 _ _) _ _ (by
      left; simp only [List.length_take, hPm, show (UInt256.ofNat 96).toNat = 96 from rfl,
        show (UInt256.ofNat 104).toNat = 104 from rfl]; omega)) ?_
    exact memHas_wb32 hFR _ _
  -- the 16 calls of `fors`
  have hsigF : memHas ee.calldata (off.toNat + 18) ((sig.drop 18).take 3168) :=
    memHas_take (memHas_drop hsig _ (by omega)) _
  obtain ⟨w15, m1, _, _, _, r1, hw15, h10, h196⟩ := fors_loop (A := adrs 0 (D.toNat / 2 ^ 72 % 2 ^ 23) FORS_ROOTS (D.toNat / 2 ^ 64 % 2 ^ 5))
    (adrs_length _ _ _ _ _ _) (by simp; omega) (leanSphincsJumpdest rfl rfl) hPm (by simp; omega) hsigF (by omega) hcds
    hFT h00 h096 r0
  obtain ⟨_, _, _, r2⟩ := leanSphincs_block_11221_packed (by simp; omega) r1
  -- the FORS key
  have hfl := flat_length (P := Pb.take 18) (tree := D.toNat / 2 ^ 72 % 2 ^ 23) (leaf := D.toNat / 2 ^ 64 % 2 ^ 5) (D := D)
    (sigF := (sig.drop 18).take 3168) (by simp; omega) 15 (by omega)
  have hPA : (Pb.take 18 ++ adrs 0 (D.toNat / 2 ^ 72 % 2 ^ 23) FORS_ROOTS (D.toNat / 2 ^ 64 % 2 ^ 5)).length = 40 := by
    simp [hPm, adrs_length]
  have hbuf : memHas (w15.toByteArray.write 0 m1 (UInt256.ofNat 406).toNat 32) (UInt256.ofNat 96).toNat
      (Pb.take 18 ++ adrs 0 (D.toNat / 2 ^ 72 % 2 ^ 23) FORS_ROOTS (D.toNat / 2 ^ 64 % 2 ^ 5) ++
        (List.range 16).flatMap (mroot (Pb.take 18) (D.toNat / 2 ^ 72 % 2 ^ 23) (D.toNat / 2 ^ 64 % 2 ^ 5) D.toNat
          ((sig.drop 18).take 3168))) := by
    rw [show (UInt256.ofNat 406).toNat = 406 from rfl, show (UInt256.ofNat 96).toNat = 96 from rfl, flatMap_range_succ,
      ← List.append_assoc, memHas_append]
    refine ⟨memHas_wword_frame h196 _ _ (by left; simp only [List.length_append, hfl, hPA]; omega), ?_⟩
    rw [List.length_append, hPA, hfl]
    exact memHas_wword hw15 _ _
  have hFPK := kec_wrep (n := UInt256.ofNat 328) hbuf (by
    rw [List.length_append, hPA, flat_length (by simp; omega) 16 le_rfl]; rfl)
  replace hFPK : wrep (keccakWord (UInt256.ofNat 96) (UInt256.ofNat 328) (w15.toByteArray.write 0 m1 (UInt256.ofNat 406).toNat 32))
      (Pure.forsPkFromSigP (Pb.take 18) (D.toNat / 2 ^ 72 % 2 ^ 23) (D.toNat / 2 ^ 64 % 2 ^ 5)
        ((List.range 16).map fun c ↦ D.toNat / 2 ^ (246 - 10 * c) % 1024) ((sig.drop 18).take 3168)) := by
    rw [forsPk_eq _ _ _ _ _ (by simp; omega), thP_eq]; exact hFPK
  have h20 : memHas (w15.toByteArray.write 0 m1 (UInt256.ofNat 406).toNat 32) 0 ((Pb.take 18).take 8) :=
    memHas_wword_frame h10 _ _ (by left; simp only [List.length_take, hPm, show (UInt256.ofNat 406).toNat = 406 from rfl]; omega)
  have h296 : memHas (w15.toByteArray.write 0 m1 (UInt256.ofNat 406).toNat 32) 96 ((Pb.take 18).take 8) := by
    have := memHas_take hbuf 8
    rwa [List.append_assoc, List.take_append_of_le_length (by omega)] at this
  -- layer 0
  have hp0 : (off + UInt256.ofNat 3186).toNat = off.toNat + 3186 := off_toNat 3186 (by omega) hcds
  have hsig0 : memHas ee.calldata (off + UInt256.ofNat 3186).toNat ((sig.drop 3186).take 742) := by
    rw [hp0]; exact memHas_take (memHas_drop hsig _ (by omega)) _
  rcases layer_spec 5 (by norm_num) (by norm_num) (position0 D.toNat) (by simp; omega) (leanSphincsJumpdest rfl rfl) hPm
      (by simp; omega) hsig0 (by rw [hp0]; omega) hcds h20 h296 hwA0 hFPK (wb32_type hPm (wT0_wb32 (D := D) hP) 2 (by norm_num))
      (idx_toNat D 64 5 (by norm_num) (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (by rw [off_toNat 3838 (by omega) hcds, hp0])
      (fun w m' aw k C r => leanSphincs_block_11242_packed (by simp; omega) r)
      (fun v m' aw k C r => path5_run (by simp; omega) (leanSphincsJumpdest rfl rfl) r) r2
    with ⟨hn, hr⟩ | ⟨pk1, hpk1, w1, m3, _, _, _, r3, hw1, h30, h396⟩
  · rw [hn]; simpa using hr
  rw [hpk1]; dsimp only
  -- layer 1
  obtain ⟨_, _, _, r4⟩ := leanSphincs_block_11264_packed (by simp; omega) r3
  have hp1 : (off + UInt256.ofNat 3928).toNat = off.toNat + 3928 := off_toNat 3928 (by omega) hcds
  have hsig1 : memHas ee.calldata (off + UInt256.ofNat 3928).toNat (((sig.drop 3186).drop 742).take 742) := by
    rw [hp1, List.drop_drop]; exact memHas_take (memHas_drop hsig _ (by omega)) _
  rcases layer_spec 5 (by norm_num) (by norm_num) (position1 D.toNat) (by simp; omega) (leanSphincsJumpdest rfl rfl) hPm
      (by simp; omega) hsig1 (by rw [hp1]; omega) hcds h30 h396 (wA1_wb32 (D := D) hP) hw1 (wT1_wb32 (D := D) hP)
      (idx_toNat D 72 5 (by norm_num) (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (by rw [off_toNat 4580 (by omega) hcds, hp1])
      (fun w m' aw k C r => leanSphincs_block_11368_packed (by simp; omega) r)
      (fun v m' aw k C r => path5_run (by simp; omega) (leanSphincsJumpdest rfl rfl) r) r4
    with ⟨hn, hr⟩ | ⟨pk2, hpk2, w2, m5, _, _, _, r5, hw2, h50, h596⟩
  · rw [hn]; simpa using hr
  rw [hpk2]; dsimp only
  -- layer 2
  obtain ⟨_, _, _, r6⟩ := leanSphincs_block_11390_packed (by simp; omega) r5
  have hp2 : (off + UInt256.ofNat 4670).toNat = off.toNat + 4670 := off_toNat 4670 (by omega) hcds
  have hsig2 : memHas ee.calldata (off + UInt256.ofNat 4670).toNat (((sig.drop 3186).drop 742).drop 742) := by
    rw [hp2, List.drop_drop, List.drop_drop]; exact memHas_drop hsig _ (by omega)
  rcases layer_spec 18 (by norm_num) (by norm_num) (position2 D.toNat) (by simp; omega) (leanSphincsJumpdest rfl rfl) hPm
      (by simp; omega) hsig2 (by rw [hp2]; omega) hcds h50 h596 (wA2_wb32 (D := D) hP) hw2 (wT2_wb32 hP)
      (idx_toNat D 77 18 (by norm_num) (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (by rw [off_toNat 5322 (by omega) hcds, hp2])
      (fun w m' aw k C r => leanSphincs_block_11445_packed (by simp; omega) r)
      (fun v m' aw k C r => path18_run (by simp; omega) (leanSphincsJumpdest rfl rfl) r) r6
    with ⟨hn, hr⟩ | ⟨pk3, hpk3, w3, m7, _, _, _, r7, hw3, -, -⟩
  · rw [hn]; simpa using hr
  rw [hpk3]; dsimp only
  -- the verdict
  have r8 := leanSphincs_block_11460 (by simp; omega) r7
  rw [verdict hw3 hP hRt hM1, output_bool] at r8
  exact r8




end LeanSphincs
