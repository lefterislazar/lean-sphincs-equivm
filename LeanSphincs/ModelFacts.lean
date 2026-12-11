import LeanSphincs.Pure

/-!
# LeanSphincs: facts about the model's lists

`Spec.chunks` is Batteries' `List.toChunks`, whose loop is private and has no lemmas: `chunks_eq`
says what it is on a list of whole chunks. Then the big-endian encodings and the address.
-/

namespace LeanSphincs.Chunks

open Lean Elab Term Meta in
/-- The private loop of `List.toChunks` (Batteries), which has no lemmas. -/
elab "toChunksGo%" t:term : term => do
  let n := Name.mkStr (Name.mkStr (Name.mkStr (Name.mkNum `_private.Batteries.Data.List.Basic 0) "List")
    "toChunks") "go"
  let α ← elabType t
  let u ← getLevel α
  let some u := u.dec | throwError "toChunksGo%: not a type"
  return mkApp (mkConst n [u]) α

/-- The loop of `List.toChunks`. -/
def go {α : Type u} : ℕ → List α → Array α → Array (List α) → List (List α) := toChunksGo% α

theorem go_nil {α : Type u} (n : ℕ) (a : Array α) (b : Array (List α)) :
    go n [] a b = (b.push a.toList).toList := rfl

theorem go_cons {α : Type u} (n : ℕ) (x : α) (xs : List α) (a : Array α) (b : Array (List α)) :
    go n (x :: xs) a b =
      if a.size == n then go n xs ((Array.mkEmpty n).push x) (b.push a.toList) else go n xs (a.push x) b := rfl

theorem toChunks_cons {α : Type u} (n : ℕ) (x : α) (xs : List α) :
    (x :: xs).toChunks (n + 1) = go (n + 1) xs #[x] #[] := rfl

/-- Chunks of `n + 1`, by recursion. -/
def C (n : ℕ) (l : List α) : List (List α) :=
  if h : l = [] then [] else l.take (n + 1) :: C n (l.drop (n + 1))
termination_by l.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr h; omega

theorem C_nil (n : ℕ) : C n ([] : List α) = [] := by rw [C]; simp

theorem C_cons (n : ℕ) (l : List α) (h : l ≠ []) : C n l = l.take (n + 1) :: C n (l.drop (n + 1)) := by
  rw [C, dif_neg h]

theorem C_short (n : ℕ) (l : List α) (h : l ≠ []) (hl : l.length ≤ n + 1) : C n l = [l] := by
  rw [C_cons n l h, List.take_of_length_le hl, List.drop_eq_nil_of_le hl, C_nil]

theorem go_eq (n : ℕ) : ∀ (xs : List α) (acc₁ : Array α) (acc₂ : Array (List α)),
    0 < acc₁.size → acc₁.size ≤ n + 1 →
    go (n + 1) xs acc₁ acc₂ = acc₂.toList ++ C n (acc₁.toList ++ xs)
  | [], acc₁, acc₂, h0, h1 => by
    rw [go_nil, List.append_nil, C_short n _ (by intro h; simp_all) (by simpa using h1)]
    simp
  | x :: xs, acc₁, acc₂, h0, h1 => by
    rw [go_cons]
    split_ifs with h
    · have hs : acc₁.size = n + 1 := by simpa using h
      rw [go_eq n xs _ _ (by simp) (by simp)]
      rw [C_cons n (acc₁.toList ++ x :: xs) (by intro h; simp_all),
        List.take_append_of_le_length (by simp [hs]), List.take_of_length_le (by simp [hs]),
        List.drop_append_of_le_length (by simp [hs]), List.drop_of_length_le (by simp [hs])]
      simp
    · have hs : acc₁.size ≠ n + 1 := by simpa using h
      rw [go_eq n xs _ _ (by simp) (by simp; omega)]
      simp

theorem toChunks_eq (n : ℕ) (l : List α) : l.toChunks (n + 1) = C n l := by
  cases l with
  | nil => rw [C_nil]; rfl
  | cons x xs =>
    rw [toChunks_cons]
    rw [go_eq n xs _ _ (by simp) (by simp)]
    simp

/-- A list of `k` chunks of `n + 1`. -/
theorem C_eq (n : ℕ) : ∀ (k : ℕ) (l : List α), l.length = (n + 1) * k →
    C n l = (List.range k).map fun i ↦ (l.drop ((n + 1) * i)).take (n + 1)
  | 0, l, h => by
    rw [Nat.mul_zero, List.length_eq_zero_iff] at h; subst h; rw [C_nil]; rfl
  | k + 1, l, h => by
    rw [C_cons n l (by intro h'; subst h'; simp at h),
      C_eq n k _ (by simp only [List.length_drop, h]; rw [Nat.mul_succ]; omega),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.drop_drop]
    congr 2; rw [Nat.mul_succ]; omega

theorem chunks_eq (n k : ℕ) (l : List UInt8) (h : l.length = (n + 1) * k) :
    leanSphincs.Spec.chunks l (n + 1) = (List.range k).map fun i ↦ (l.drop ((n + 1) * i)).take (n + 1) := by
  rw [leanSphincs.Spec.chunks, toChunks_eq, C_eq n k l h]

end LeanSphincs.Chunks

open leanSphincs leanSphincs.Spec

namespace LeanSphincs

/-! ### Big-endian encodings and the address -/

theorem be_length (w x : ℕ) : (be w x).length = w := by simp [be]

theorem be1 (x : ℕ) (hx : x < 256) : be 1 x = [UInt8.ofNat x] := by
  simp [be]

theorem be4 (x : ℕ) (hx : x < 256) : be 4 x = [0, 0, 0, UInt8.ofNat x] := by
  simp [be, List.range_succ]
  rw [Nat.div_eq_of_lt (show x < 16777216 by omega), Nat.div_eq_of_lt (show x < 65536 by omega),
    Nat.div_eq_of_lt (show x < 256 by omega)]
  exact ⟨rfl, rfl, rfl⟩

theorem adrs_length (l t ty kp w2 w3 : ℕ) : (adrs l t ty kp w2 w3).length = 22 := by
  simp [adrs, be_length]

/-- `P` and the address up to its key pair: 32 bytes. -/
def pre32 (P : Bytes) (layer tree typ leaf : ℕ) : Bytes := P ++ be 1 layer ++ be 8 tree ++ be 1 typ ++ be 4 leaf

/-- The 39 bytes before position `0x27` in a chain step of chain `i`. -/
def Qc (P : Bytes) (layer tree leaf i : ℕ) : Bytes :=
  (pre32 P layer tree CHAIN leaf ++ [0, 0, 0]) ++ [UInt8.ofNat i, 0, 0, 0]

theorem pre32_length (P : Bytes) (hP : P.length = 18) (layer tree typ leaf : ℕ) :
    (pre32 P layer tree typ leaf).length = 32 := by simp [pre32, be_length, hP]

theorem Qc_length (P : Bytes) (hP : P.length = 18) (layer tree leaf i : ℕ) : (Qc P layer tree leaf i).length = 39 := by
  simp [Qc, pre32_length P hP]

theorem Qc_adrs (P : Bytes) (layer tree leaf i j : ℕ) (hi : i < 256) (hj : j < 256) :
    Qc P layer tree leaf i ++ [UInt8.ofNat j] = P ++ adrs layer tree CHAIN leaf i j := by
  simp [Qc, pre32, adrs, be4 i hi, be4 j hj]

/-- The address with key pair `leaf` and both words zero, after `P`. -/
theorem adrs_pre (P : Bytes) (layer tree typ leaf : ℕ) :
    P ++ adrs layer tree typ leaf = pre32 P layer tree typ leaf ++ [0, 0, 0, 0, 0, 0, 0, 0] := by
  simp [adrs, pre32, be4 0 (by norm_num)]

end LeanSphincs
