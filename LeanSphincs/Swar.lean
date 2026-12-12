import LeanSphincs.Bytes
import LeanSphincs.Common

/-!
# LeanSphincs: the digit sum of `wots`, in lanes

`wots` sums the 40 digits of the top 160 bits of a word without a loop: it adds the two digits of
each byte (masks `0x0f…`), the two bytes of each 16-bit lane (masks `0x00ff…`), and the ten lanes
by a multiplication by `0x0001…0001`, whose lane 9 is their sum. `swarWord_toNat` says the result
is the sum of the digits as `Spec.digits` reads them. Lanes are `pl`, numbers of `L` lanes of
`s` bits; no lane overflows, which is what each step's bound says.
-/

open Ethereum Reasoning.Theory

namespace LeanSphincs.Swar

/-- `L` lanes of `s` bits, lane `j` holding `f j`, lane 0 lowest. -/
def pl (s : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | L + 1, f => f 0 + 2 ^ s * pl s L (fun j ↦ f (j + 1))

/-- The mask of the low `r` bits of each of `L` lanes of `s` bits. -/
def laneMask (s r L : ℕ) : ℕ := pl s L fun _ ↦ 2 ^ r - 1

theorem and_split (x c Y s : ℕ) (hc : c < 2 ^ s) :
    x &&& (c + 2 ^ s * Y) = (x % 2 ^ s &&& c) + 2 ^ s * (x / 2 ^ s &&& Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have key : ∀ (a : ℕ) (b : ℕ), a < 2 ^ s → (a + 2 ^ s * b).testBit i =
      if i < s then a.testBit i else b.testBit (i - s) := by
    intro a b ha
    split_ifs with hi
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      congr 2
      obtain ⟨k, rfl⟩ : ∃ k, s = i + 1 + k := ⟨s - (i + 1), by omega⟩
      rw [pow_add, pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
        Nat.add_mul_mod_self_left]
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      congr 2
      obtain ⟨k, rfl⟩ : ∃ k, i = s + k := ⟨i - s, by omega⟩
      rw [Nat.add_sub_cancel_left, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]
  have hx : x = x % 2 ^ s + 2 ^ s * (x / 2 ^ s) := (Nat.mod_add_div x _).symm
  rw [Nat.testBit_and, key _ _ hc, key _ _ (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by positivity)))]
  conv_lhs => rw [hx, key _ _ (Nat.mod_lt _ (by positivity))]
  split_ifs <;> simp [Nat.testBit_and]

/-- AND with a lane mask keeps the low `r` bits of each lane. -/
theorem and_laneMask (s r : ℕ) (hr : r ≤ s) :
    ∀ (L x : ℕ), x &&& laneMask s r L = pl s L (fun j ↦ x / 2 ^ (s * j) % 2 ^ r)
  | 0, x => by simp [laneMask, pl]
  | L + 1, x => by
    have ih := and_laneMask s r hr L (x / 2 ^ s)
    unfold laneMask at *
    have hp : 0 < 2 ^ r := by positivity
    rw [pl, and_split _ _ _ _ (by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hr; omega),
      ih, pl]
    congr 1
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr)]; simp
    · congr 1; congr 1; funext j
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring

theorem pl_add (s L : ℕ) (f g : ℕ → ℕ) : pl s L f + pl s L g = pl s L (fun j ↦ f j + g j) := by
  induction L generalizing f g with
  | zero => rfl
  | succ L ih => simp only [pl]; rw [← ih]; ring

theorem pl_congr (s L : ℕ) (f g : ℕ → ℕ) (h : ∀ j < L, f j = g j) : pl s L f = pl s L g := by
  induction L generalizing f g with
  | zero => rfl
  | succ L ih =>
    simp only [pl]; rw [h 0 (by omega), ih _ _ (fun j hj ↦ h (j + 1) (by omega))]

theorem pl_lt (s L : ℕ) (f : ℕ → ℕ) (h : ∀ j < L, f j < 2 ^ s) : pl s L f < 2 ^ (s * L) := by
  induction L generalizing f with
  | zero => simp [pl]
  | succ L ih =>
    simp only [pl]
    have h1 := ih (fun j ↦ f (j + 1)) (fun j hj ↦ h (j + 1) (by omega))
    have h0 := h 0 (by omega)
    rw [Nat.mul_succ, pow_add]
    have : 2 ^ s * pl s L (fun j ↦ f (j + 1)) + 2 ^ s ≤ 2 ^ s * 2 ^ (s * L) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    nlinarith

/-- Lane `k` of lanes that each fit. -/
theorem pl_digit (s L : ℕ) (f : ℕ → ℕ) (h : ∀ j < L, f j < 2 ^ s) :
    ∀ k < L, pl s L f / 2 ^ (s * k) % 2 ^ s = f k := by
  induction L generalizing f with
  | zero => intro k hk; omega
  | succ L ih =>
    intro k hk
    simp only [pl]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (h 0 (by omega))
    | succ k =>
      rw [Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (s * k)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
      exact ih (fun j ↦ f (j + 1)) (fun j hj ↦ h (j + 1) (by omega)) k (by omega)

theorem m1_eq : laneMask 8 4 20 = 85970684548876642247275578395075471744466620175 := by decide
theorem m2_eq : laneMask 16 8 10 = 5686776798952929642815894290724836652357714175 := by decide
theorem ones_eq : pl 16 10 (fun _ ↦ 1) = 22301085486089920167905467806764065303363585 := by decide

/-- The digit sum the code computes, of the word `K`. -/
def swarWord (K : UInt256) : UInt256 :=
  UInt256.land (UInt256.shiftRight (UInt256.mul ((UInt256.land ((UInt256.land (UInt256.shiftRight K (UInt256.ofNat 96)) (UInt256.ofNat 85970684548876642247275578395075471744466620175)) + (UInt256.land (UInt256.shiftRight K (UInt256.ofNat 100)) (UInt256.ofNat 85970684548876642247275578395075471744466620175))) (UInt256.ofNat 5686776798952929642815894290724836652357714175)) + (UInt256.land (UInt256.shiftRight ((UInt256.land (UInt256.shiftRight K (UInt256.ofNat 96)) (UInt256.ofNat 85970684548876642247275578395075471744466620175)) + (UInt256.land (UInt256.shiftRight K (UInt256.ofNat 100)) (UInt256.ofNat 85970684548876642247275578395075471744466620175))) (UInt256.ofNat 8)) (UInt256.ofNat 5686776798952929642815894290724836652357714175))) (UInt256.ofNat 22301085486089920167905467806764065303363585)) (UInt256.ofNat 144)) (UInt256.ofNat 65535)

theorem land_toNat' (a b : UInt256) : (UInt256.land a b).toNat = a.toNat &&& b.toNat := by
  show Nat.land a.toNat b.toNat % UInt256.size = _
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left a.val.isLt)

private theorem mul_toNat_aux (a b : UInt256) : (UInt256.mul a b).toNat = a.toNat * b.toNat % UInt256.size := rfl

theorem mul_toNat' (a b : UInt256) : (UInt256.mul a b).toNat = a.toNat * b.toNat % UInt256.size :=
  mul_toNat_aux a b

private theorem size_eq_aux : UInt256.size = 2 ^ 256 := rfl

theorem size_eq' : UInt256.size = 2 ^ 256 := size_eq_aux

private theorem add_toNat_aux (a b : UInt256) : (a + b).toNat = (a.toNat + b.toNat) % UInt256.size := rfl

theorem add_toNat' (a b : UInt256) : (a + b).toNat = (a.toNat + b.toNat) % UInt256.size :=
  add_toNat_aux a b

/-- Step 1 and 2: the lanes of 16 bits hold the sums of 4 digits. -/
theorem swar_b (t : ℕ) :
    let A := (t &&& laneMask 8 4 20) + (t / 2 ^ 4 &&& laneMask 8 4 20)
    (A &&& laneMask 16 8 10) + (A / 2 ^ 8 &&& laneMask 16 8 10) =
      pl 16 10 (fun k ↦ (t / 2 ^ (8 * (2 * k)) % 2 ^ 4 + t / 2 ^ 4 / 2 ^ (8 * (2 * k)) % 2 ^ 4) +
        (t / 2 ^ (8 * (2 * k + 1)) % 2 ^ 4 + t / 2 ^ 4 / 2 ^ (8 * (2 * k + 1)) % 2 ^ 4)) := by
  intro A
  have hA : A = pl 8 20 (fun j ↦ t / 2 ^ (8 * j) % 2 ^ 4 + t / 2 ^ 4 / 2 ^ (8 * j) % 2 ^ 4) := by
    show (t &&& laneMask 8 4 20) + (t / 2 ^ 4 &&& laneMask 8 4 20) = _
    rw [and_laneMask 8 4 (by norm_num), and_laneMask 8 4 (by norm_num), pl_add]
  have hlt : ∀ j < 20, t / 2 ^ (8 * j) % 2 ^ 4 + t / 2 ^ 4 / 2 ^ (8 * j) % 2 ^ 4 < 2 ^ 8 := by
    intro j _; have := Nat.mod_lt (t / 2 ^ (8 * j)) (show 0 < 2 ^ 4 by norm_num)
    have := Nat.mod_lt (t / 2 ^ 4 / 2 ^ (8 * j)) (show 0 < 2 ^ 4 by norm_num); omega
  rw [and_laneMask 16 8 (by norm_num), and_laneMask 16 8 (by norm_num), pl_add]
  apply pl_congr
  intro k hk
  rw [show 16 * k = 8 * (2 * k) by ring, Nat.div_div_eq_div_mul, ← pow_add,
    show 8 + 8 * (2 * k) = 8 * (2 * k + 1) by ring, hA, pl_digit 8 20 _ hlt _ (by omega),
    pl_digit 8 20 _ hlt _ (by omega)]

set_option maxHeartbeats 4000000 in
/-- Step 3: the multiplication by `0x0001…0001` adds the lanes into lane 9. -/
theorem swar_mul (c : ℕ → ℕ) (hc : ∀ k < 10, c k ≤ 62) :
    pl 16 10 c * 22301085486089920167905467806764065303363585 % 2 ^ 256 / 2 ^ 144 % 2 ^ 16 =
      c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 := by
  simp only [pl]
  have := hc 0 (by omega); have := hc 1 (by omega); have := hc 2 (by omega); have := hc 3 (by omega); have := hc 4 (by omega)
  have := hc 5 (by omega); have := hc 6 (by omega); have := hc 7 (by omega); have := hc 8 (by omega); have := hc 9 (by omega)
  generalize c 0 = c0, c 1 = c1, c 2 = c2, c 3 = c3, c 4 = c4, c 5 = c5, c 6 = c6, c 7 = c7, c 8 = c8, c 9 = c9 at *
  have hx : (c0 + 2 ^ 16 * (c1 + 2 ^ 16 * (c2 + 2 ^ 16 * (c3 + 2 ^ 16 * (c4 + 2 ^ 16 * (c5 + 2 ^ 16 * (c6 + 2 ^ 16 * (c7 + 2 ^ 16 * (c8 + 2 ^ 16 * (c9 + 2 ^ 16 * 0)))))))))) * 22301085486089920167905467806764065303363585 =
      (((c0) * 2 ^ 0 + (c0+c1) * 2 ^ 16 + (c0+c1+c2) * 2 ^ 32 + (c0+c1+c2+c3) * 2 ^ 48 + (c0+c1+c2+c3+c4) * 2 ^ 64 + (c0+c1+c2+c3+c4+c5) * 2 ^ 80 + (c0+c1+c2+c3+c4+c5+c6) * 2 ^ 96 + (c0+c1+c2+c3+c4+c5+c6+c7) * 2 ^ 112 + (c0+c1+c2+c3+c4+c5+c6+c7+c8) * 2 ^ 128) + 2 ^ 144 * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9)) + 2 ^ 160 * ((c1+c2+c3+c4+c5+c6+c7+c8+c9) * 2 ^ 0 + (c2+c3+c4+c5+c6+c7+c8+c9) * 2 ^ 16 + (c3+c4+c5+c6+c7+c8+c9) * 2 ^ 32 + (c4+c5+c6+c7+c8+c9) * 2 ^ 48 + (c5+c6+c7+c8+c9) * 2 ^ 64 + (c6+c7+c8+c9) * 2 ^ 80 + (c7+c8+c9) * 2 ^ 96 + (c8+c9) * 2 ^ 112 + (c9) * 2 ^ 128) := by ring
  rw [hx]
  have hL : (c0) * 2 ^ 0 + (c0+c1) * 2 ^ 16 + (c0+c1+c2) * 2 ^ 32 + (c0+c1+c2+c3) * 2 ^ 48 + (c0+c1+c2+c3+c4) * 2 ^ 64 + (c0+c1+c2+c3+c4+c5) * 2 ^ 80 + (c0+c1+c2+c3+c4+c5+c6) * 2 ^ 96 + (c0+c1+c2+c3+c4+c5+c6+c7) * 2 ^ 112 + (c0+c1+c2+c3+c4+c5+c6+c7+c8) * 2 ^ 128 < 2 ^ 144 := by norm_num; omega
  have hS : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 < 2 ^ 16 := by omega
  generalize ((c0) * 2 ^ 0 + (c0+c1) * 2 ^ 16 + (c0+c1+c2) * 2 ^ 32 + (c0+c1+c2+c3) * 2 ^ 48 + (c0+c1+c2+c3+c4) * 2 ^ 64 + (c0+c1+c2+c3+c4+c5) * 2 ^ 80 + (c0+c1+c2+c3+c4+c5+c6) * 2 ^ 96 + (c0+c1+c2+c3+c4+c5+c6+c7) * 2 ^ 112 + (c0+c1+c2+c3+c4+c5+c6+c7+c8) * 2 ^ 128) = Lv at *
  generalize (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9) = Sv at *
  generalize ((c1+c2+c3+c4+c5+c6+c7+c8+c9) * 2 ^ 0 + (c2+c3+c4+c5+c6+c7+c8+c9) * 2 ^ 16 + (c3+c4+c5+c6+c7+c8+c9) * 2 ^ 32 + (c4+c5+c6+c7+c8+c9) * 2 ^ 48 + (c5+c6+c7+c8+c9) * 2 ^ 64 + (c6+c7+c8+c9) * 2 ^ 80 + (c7+c8+c9) * 2 ^ 96 + (c8+c9) * 2 ^ 112 + (c9) * 2 ^ 128) = Hv at *
  have hY : Lv + 2 ^ 144 * Sv < 2 ^ 160 := by
    have : 2 ^ 144 * Sv ≤ 2 ^ 144 * (2 ^ 16 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at this ⊢; omega
  rw [show (2 : ℕ) ^ 256 = 2 ^ 160 * 2 ^ 96 by norm_num, Nat.mod_mul, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hY, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hY, Nat.zero_add]
  rw [show (2 : ℕ) ^ 160 = 2 ^ 144 * 2 ^ 16 by norm_num, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hL, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hS]

theorem swar_sum (t : ℕ) :
    pl 16 10 (fun k ↦ (t / 2 ^ (8 * (2 * k)) % 2 ^ 4 + t / 2 ^ 4 / 2 ^ (8 * (2 * k)) % 2 ^ 4) +
        (t / 2 ^ (8 * (2 * k + 1)) % 2 ^ 4 + t / 2 ^ 4 / 2 ^ (8 * (2 * k + 1)) % 2 ^ 4)) *
      22301085486089920167905467806764065303363585 % 2 ^ 256 / 2 ^ 144 % 2 ^ 16 =
    ((List.range 40).map fun i ↦ t / 2 ^ (4 * (39 - i)) % 16).sum := by
  rw [swar_mul _ (fun k _ ↦ by omega)]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.nil_append, Nat.div_div_eq_div_mul, ← pow_add]
  norm_num
  omega

set_option maxHeartbeats 1000000 in
/-- **The digit sum**: the code's lanes add the 40 digits of the top 160 bits of `K`. -/
theorem swarWord_toNat (K : UInt256) :
    (swarWord K).toNat = ((List.range 40).map fun i ↦ K.toNat / 2 ^ (256 - 4 * (i + 1)) % 16).sum := by
  unfold swarWord
  have hK := toNat_lt_256pow K
  simp only [land_toNat', mul_toNat', add_toNat', shiftRight_toNat _ 96 (by norm_num),
    shiftRight_toNat _ 100 (by norm_num), shiftRight_toNat _ 8 (by norm_num), shiftRight_toNat _ 144 (by norm_num),
    lit_toNat 85970684548876642247275578395075471744466620175 (by norm_num), lit_toNat 5686776798952929642815894290724836652357714175 (by norm_num), lit_toNat 22301085486089920167905467806764065303363585 (by norm_num),
    lit_toNat 65535 (by norm_num), size_eq']
  rw [← m1_eq, ← m2_eq, show (100 : ℕ) = 4 + 96 by rfl, pow_add, Nat.mul_comm (2 ^ 4), ← Nat.div_div_eq_div_mul]
  have h1 : ∀ x, x &&& laneMask 8 4 20 ≤ 85970684548876642247275578395075471744466620175 :=
    fun x ↦ m1_eq ▸ Nat.and_le_right
  have h2 : ∀ x, x &&& laneMask 16 8 10 ≤ 5686776798952929642815894290724836652357714175 :=
    fun x ↦ m2_eq ▸ Nat.and_le_right
  have hA : (K.toNat / 2 ^ 96 &&& laneMask 8 4 20) + (K.toNat / 2 ^ 96 / 2 ^ 4 &&& laneMask 8 4 20) < 2 ^ 256 := by
    have := h1 (K.toNat / 2 ^ 96); have := h1 (K.toNat / 2 ^ 96 / 2 ^ 4); omega
  rw [Nat.mod_eq_of_lt hA]
  generalize hAd : (K.toNat / 2 ^ 96 &&& laneMask 8 4 20) + (K.toNat / 2 ^ 96 / 2 ^ 4 &&& laneMask 8 4 20) = A
  have hB : (A &&& laneMask 16 8 10) + (A / 2 ^ 8 &&& laneMask 16 8 10) < 2 ^ 256 := by
    have := h2 A; have := h2 (A / 2 ^ 8); omega
  rw [Nat.mod_eq_of_lt hB, ← hAd, swar_b, show (65535 : ℕ) = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    swar_sum]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 96 + 4 * (39 - i) = 256 - 4 * (i + 1) by omega]

end LeanSphincs.Swar
