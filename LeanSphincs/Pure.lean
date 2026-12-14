import LeanSphincs.KeccakBridge

/-!
# LeanSphincs: the model without the permutation oracle

`Tests.Spec.run` runs a computation of the model over Keccak-f[1600]. This file gives every function of
`formal/Scheme/Spec.lean` that `Spec.verify` uses a pure form (`thP`, `chainP`, … `verifyP`) and
proves `run (f …) = fP …` (`run_verify`), with `run_keccak256` (`KeccakBridge.lean`) as the only
fact about the permutation: the traces never mention `simulateQ`.
-/

open OracleComp OracleSpec

namespace LeanSphincs.Pure

open leanSphincs leanSphincs.Spec

/-! ### `run` through binds, folds and maps -/

theorem run_foldlM {α β : Type} (f : β → α → Perm β) (l : List α) (b : β) :
    Tests.Spec.run (l.foldlM f b) = l.foldl (fun b a ↦ Tests.Spec.run (f b a)) b := by
  induction l generalizing b with
  | nil => exact KB.run_pure b
  | cons a l ih => rw [List.foldlM_cons, KB.run_bind, ih, List.foldl_cons]

theorem run_mapM {α β : Type} (f : α → Perm β) (l : List α) :
    Tests.Spec.run (l.mapM f) = l.map (fun a ↦ Tests.Spec.run (f a)) := by
  induction l with
  | nil => exact KB.run_pure _
  | cons a l ih =>
    rw [List.mapM_cons, KB.run_bind, KB.run_bind, ih, KB.run_pure, List.map_cons]

/-! ### Pure forms -/

/-- The scheme's hash `th`, over evmlean's `KEC`. -/
def thP (P address x : Bytes) : Bytes := ((Ethereum.KEC ⟨(P ++ address ++ x).toArray⟩).toList).take N

def chainP (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) : Bytes :=
  (List.range' start (stop - start)).foldl
    (fun value j ↦ thP P (adrs layer tree CHAIN leaf i j) value) value

def digitsP (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) : List ℕ :=
  let h := toNat ((Ethereum.KEC ⟨(P ++ adrs layer tree ENCODING leaf ++ M ++ counter).toArray⟩).toList)
  (List.range V).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16

def wotsPkFromSigP (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) : Option Bytes :=
  let x := digitsP P layer tree leaf M (sig.take 4)
  if x.sum ≠ T then none else
    some (thP P (adrs layer tree WOTS_PK leaf)
      ((chunks (sig.drop 4) N).zipIdx.map fun (value, i) ↦
        chainP P layer tree leaf i value (x.getD i 0) (W - 1)).flatten)

def climbP (node : ℕ → ℕ → Bytes → Bytes) (value : Bytes) (index : ℕ) (path : List Bytes) : Bytes :=
  path.zipIdx.foldl (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

def treeNodeP (P : Bytes) (layer tree : ℕ) : ℕ → ℕ → Bytes → Bytes :=
  fun z i x ↦ thP P (adrs layer tree TREE 0 z i) x

def forsNodeP (P : Bytes) (tree leaf c : ℕ) : ℕ → ℕ → Bytes → Bytes :=
  fun z i x ↦ thP P (adrs 0 tree FORS_TREE leaf z (c * 2 ^ (A - z) + i)) x

def forsRootP (P : Bytes) (tree leaf : ℕ) (s : ℕ) (opening : Bytes) (c : ℕ) : Bytes :=
  climbP (forsNodeP P tree leaf c) (forsNodeP P tree leaf c 0 s (opening.take N)) s
    (chunks (opening.drop N) N)

def forsPkFromSigP (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) : Bytes :=
  thP P (adrs 0 tree FORS_ROOTS leaf)
    ((indices.zip (chunks sig ((A + 1) * N))).zipIdx.map fun ((s, opening), c) ↦
      forsRootP P tree leaf s opening c).flatten

def digestP (R P root m : Bytes) : ℕ × List ℕ :=
  let d := (Ethereum.KEC ⟨(R ++ P ++ root ++ FRAME ++ m).toArray⟩).toList
  let bits := toNat (d.take 22)
  let index := toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5
  (index, (List.range K).map fun c ↦ bits / 2 ^ (176 - A * (c + 1)) % 2 ^ A)

def verifyLayerP (P : Bytes) (index layer : ℕ) (M sig : Bytes) : Option Bytes :=
  (wotsPkFromSigP P layer (position index layer).1 (position index layer).2 M (sig.take (4 + V * N))).map
    fun pk ↦ climbP (treeNodeP P layer (position index layer).1) pk (position index layer).2
      (chunks (sig.drop (4 + V * N)) N)

def verifyP (pk m sig : Bytes) : Bool :=
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then false else
    let P := pk.take N
    let root := pk.drop N
    let dg := digestP (sig.take N) P root m
    let M := forsPkFromSigP P (position dg.1 0).1 (position dg.1 0).2 dg.2
      ((sig.drop N).take (K * (A + 1) * N))
    let s0 := sig.drop (N + K * (A + 1) * N)
    match verifyLayerP P dg.1 0 M (s0.take (4 + V * N + 5 * N)) with
    | none => false
    | some M =>
      let s1 := s0.drop (4 + V * N + 5 * N)
      match verifyLayerP P dg.1 1 M (s1.take (4 + V * N + 5 * N)) with
      | none => false
      | some M =>
        let s2 := s1.drop (4 + V * N + 5 * N)
        match verifyLayerP P dg.1 2 M s2 with
        | none => false
        | some M => M == root

/-! ### The model run is the pure form -/

theorem run_th (P address x : Bytes) : Tests.Spec.run (th P address x) = thP P address x := by
  rw [th, KB.run_map, LeanSphincs.run_keccak256]; rfl

theorem run_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    Tests.Spec.run (chain P layer tree leaf i value start stop) = chainP P layer tree leaf i value start stop := by
  rw [chain, run_foldlM]; simp only [run_th]; rfl

theorem run_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    Tests.Spec.run (digits P layer tree leaf M counter) = digitsP P layer tree leaf M counter := by
  rw [digits, KB.run_bind, KB.run_map, LeanSphincs.run_keccak256, KB.run_pure]; rfl

theorem run_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) :
    Tests.Spec.run (wotsPkFromSig P layer tree leaf M sig) = wotsPkFromSigP P layer tree leaf M sig := by
  rw [wotsPkFromSig, KB.run_bind, run_digits, wotsPkFromSigP]
  split_ifs with h
  · exact KB.run_pure _
  · rw [KB.run_bind, KB.run_map, run_th, run_mapM]
    simp only [run_chain]

theorem run_climb (node : ℕ → ℕ → Bytes → Perm Bytes) (nodeP : ℕ → ℕ → Bytes → Bytes)
    (hn : ∀ z i x, Tests.Spec.run (node z i x) = nodeP z i x) (value : Bytes) (index : ℕ) (path : List Bytes) :
    Tests.Spec.run (climb node value index path) = climbP nodeP value index path := by
  rw [climb, run_foldlM]; simp only [hn]; rfl

theorem run_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) :
    Tests.Spec.run (forsPkFromSig P tree leaf indices sig) = forsPkFromSigP P tree leaf indices sig := by
  rw [forsPkFromSig, KB.run_bind, run_mapM, run_th, forsPkFromSigP]
  congr 2
  apply List.map_congr_left
  rintro ⟨⟨s, opening⟩, c⟩ -
  simp only
  rw [KB.run_bind, forsNode, run_th]
  exact run_climb (forsNode P tree leaf c) (forsNodeP P tree leaf c) (fun z i x ↦ run_th _ _ _) _ _ _

theorem run_digest (R P root m : Bytes) : Tests.Spec.run (digest R P root m) = digestP R P root m := by
  rw [digest, KB.run_bind, LeanSphincs.run_keccak256, KB.run_pure]; rfl

theorem run_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) :
    Tests.Spec.run (verifyLayer P index layer M sig) = verifyLayerP P index layer M sig := by
  rw [verifyLayer, verifyLayerP]
  simp only []
  rw [KB.run_bind, run_wotsPkFromSig]
  cases wotsPkFromSigP P layer (position index layer).1 (position index layer).2 M (sig.take (4 + V * N)) with
  | none => exact KB.run_pure _
  | some pk =>
    simp only [Option.map_some]
    rw [KB.run_map]
    exact congrArg some (run_climb (treeNode P layer (position index layer).1)
      (treeNodeP P layer (position index layer).1) (fun z i x ↦ run_th _ _ _) _ _ _)

theorem run_verify (pk m sig : Bytes) : Tests.Spec.run (verify pk m sig) = verifyP pk m sig := by
  rw [verify, verifyP]
  split_ifs with h
  · exact KB.run_pure _
  · simp only []
    rw [KB.run_bind, run_digest, KB.run_bind, run_forsPkFromSig, KB.run_bind, run_verifyLayer]
    generalize verifyLayerP _ _ 0 _ _ = v0
    cases v0 with
    | none => exact KB.run_pure _
    | some M =>
      simp only []
      rw [KB.run_bind, run_verifyLayer]
      generalize verifyLayerP _ _ 1 _ _ = v1
      cases v1 with
      | none => exact KB.run_pure _
      | some M =>
        simp only []
        rw [KB.run_bind, run_verifyLayer]
        generalize verifyLayerP _ _ 2 _ _ = v2
        cases v2 with
        | none => exact KB.run_pure _
        | some M => exact KB.run_pure _

end LeanSphincs.Pure
