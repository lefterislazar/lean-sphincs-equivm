import LeanSphincs.SteleFuns

/-!
# Running the Stele specification: `verify`

The model's verdict in the steps of `verify` (`verifyP_steps`), and the body of `verify` returns
`Call.accepts` of its arguments (`verify_runs`).
-/

open Stele ABI
open leanSphincs.Spec (toNat be adrs chunks)

namespace LeanSphincs.SteleProof

/-- What `verifyLayer` returns, `none` for the empty string. -/
def vl (P : List UInt8) (index layer h : ℕ) (M sig : List UInt8) : Option (List UInt8) :=
  (Pure.wotsPkFromSigP P layer (vTree index layer h) (vLeaf index layer h) M (sig.take 652)).map
    fun pk ↦ Pure.climbP (cnode P layer (vTree index layer h) 2 0 0 h) pk (vLeaf index layer h) (chunks (sig.drop 652) 18)

theorem verifyLayer_returns' (P M sig : List UInt8) (index layer h : ℕ) (hs : sig.length = 652 + 18 * h)
    (r : Option (List UInt8)) (hr : vl P index layer h M sig = r) :
    Returns "verifyLayer" [B P, I index, I layer, B M, B sig] (B (r.getD [])) :=
  hr ▸ verifyLayer_returns P M sig index layer h hs

theorem foldl_length {α : Type} (f : List UInt8 → α → List UInt8) (hf : ∀ acc x, (f acc x).length = 18) :
    ∀ (l : List α) (a : List UInt8), l ≠ [] → (l.foldl f a).length = 18
  | [], _, h => absurd rfl h
  | [x], a, _ => hf a x
  | x :: y :: l, a, _ => foldl_length f hf (y :: l) (f a x) (List.cons_ne_nil _ _)

theorem vl_some_length {P M sig N : List UInt8} {index layer h : ℕ} (hh : 0 < h)
    (hs : sig.length = 652 + 18 * h) (hv : vl P index layer h M sig = some N) : N.length = 18 := by
  rw [vl, Option.map_eq_some_iff] at hv
  obtain ⟨pk, -, rfl⟩ := hv
  rw [Pure.climbP]
  apply foldl_length _ (fun _ _ ↦ thP_length _ _ _)
  rw [show (18 : ℕ) = 17 + 1 from rfl, LeanSphincs.Chunks.chunks_eq 17 h _ (by rw [List.length_drop, hs]; omega)]
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp [List.range_succ_eq_map]

theorem treeNode_eq (P : List UInt8) (layer tree h : ℕ) :
    Pure.treeNodeP P layer tree = cnode P layer tree 2 0 0 h := by
  funext z i x; simp [Pure.treeNodeP, cnode, leanSphincs.Spec.TREE]

theorem verifyLayerP_eq (P M sig : List UInt8) (index layer h : ℕ)
    (hl : layer = 0 ∧ h = 5 ∨ layer = 1 ∧ h = 5 ∨ layer = 2 ∧ h = 18) :
    Pure.verifyLayerP P index layer M sig = vl P index layer h M sig := by
  have hp : leanSphincs.Spec.position index layer = (vTree index layer h, vLeaf index layer h) := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [Pure.verifyLayerP, vl, hp, treeNode_eq P layer _ h]
  rfl

/-- The verdict after the checks, in the steps of `verify`. -/
def vsteps (P18 R18 sig : List UInt8) (Dv : ℕ) : Bool :=
  match vl P18 (Dv / 2 ^ 72 % 2 ^ 23 * 32 + Dv / 2 ^ 64 % 32) 0 5
      (Pure.forsPkFromSigP P18 ((Dv / 2 ^ 72 % 2 ^ 23 * 32 + Dv / 2 ^ 64 % 32) / 32)
        ((Dv / 2 ^ 72 % 2 ^ 23 * 32 + Dv / 2 ^ 64 % 32) % 32)
        ((List.range 16).map fun c ↦ Dv / 2 ^ 96 / 2 ^ (150 - 10 * c) % 1024) ((sig.drop 18).take 3168))
      ((sig.drop 3186).take 742) with
  | none => false
  | some M =>
    match vl P18 (Dv / 2 ^ 72 % 2 ^ 23 * 32 + Dv / 2 ^ 64 % 32) 1 5 M ((sig.drop 3928).take 742) with
    | none => false
    | some M =>
      match vl P18 (Dv / 2 ^ 72 % 2 ^ 23 * 32 + Dv / 2 ^ 64 % 32) 2 18 M ((sig.drop 4670).take 976) with
      | none => false
      | some M => M == R18

open leanSphincs.Spec in
theorem verifyP_steps (Pl Rl m0l m1l sig : List UInt8) (hP : Pl.length = 32) (hR : Rl.length = 32)
    (hm0 : m0l.length = 32) (hm1 : m1l.length = 32) (hs : sig.length = 5646) (Dv : ℕ)
    (hD : toNat (Ethereum.KEC (bs (sig.take 18 ++ (Pl.take 18 ++ (Rl.take 18 ++ (FRAME ++ (m0l ++ m1l.take 4))))))).toList = Dv) :
    Pure.verifyP (Pl.take 18 ++ Rl.take 18) (m0l ++ m1l.take 4) sig = vsteps (Pl.take 18) (Rl.take 18) sig Dv := by
  have hdbl : (Ethereum.KEC ⟨(sig.take 18 ++ Pl.take 18 ++ Rl.take 18 ++ FRAME ++ (m0l ++ m1l.take 4)).toArray⟩).toList.length = 32 :=
    kec_len _
  have hD' : toNat (Ethereum.KEC ⟨(sig.take 18 ++ Pl.take 18 ++ Rl.take 18 ++ FRAME ++ (m0l ++ m1l.take 4)).toArray⟩).toList = Dv := by
    rw [← hD]; simp only [bs, List.append_assoc]
  generalize hdb : (Ethereum.KEC ⟨(sig.take 18 ++ Pl.take 18 ++ Rl.take 18 ++ FRAME ++ (m0l ++ m1l.take 4)).toArray⟩).toList = db at hdbl hD'
  have hdg : Pure.digestP (sig.take 18) (Pl.take 18) (Rl.take 18) (m0l ++ m1l.take 4) =
      ((Dv / 2 ^ 72 % 2 ^ 23) * 32 + Dv / 2 ^ 64 % 32,
        (List.range 16).map fun c ↦ Dv / 2 ^ 96 / 2 ^ (150 - 10 * c) % 1024) := by
    unfold Pure.digestP
    simp only [hdb]
    rw [digest_bits db hdbl, digest_index db hdbl, hD']
    congr 1
  rw [verifyP_eq (Pl.take 18) (Rl.take 18) (m0l ++ m1l.take 4) sig (by simp; omega) (by simp; omega) (by simp; omega)
    hs _ _ hdg, position0]
  unfold vsteps
  have e1 : (Dv / 2 ^ 72 % 2 ^ 23 * 32 + Dv / 2 ^ 64 % 32) / 32 = Dv / 2 ^ 72 % 2 ^ 23 := by omega
  have e2 : (Dv / 2 ^ 72 % 2 ^ 23 * 32 + Dv / 2 ^ 64 % 32) % 32 = Dv / 2 ^ 64 % 2 ^ 5 := by omega
  have e3 : (sig.drop 4670).take 976 = sig.drop 4670 := List.take_of_length_le (by simp [hs])
  simp only [e1, e2, e3, List.drop_drop, Nat.reduceAdd,
    verifyLayerP_eq _ _ _ _ 0 5 (Or.inl ⟨rfl, rfl⟩),
    verifyLayerP_eq _ _ _ _ 1 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    verifyLayerP_eq _ _ _ _ 2 18 (Or.inr (Or.inr ⟨rfl, rfl⟩))]
  repeat' split
  all_goals simp_all

theorem accepts_eq (a : Call.Args) :
    Call.accepts a = (Call.zeros (a.P.drop 18) && Call.zeros (a.root.drop 18) && Call.zeros (a.m1.drop 4) &&
      Pure.verifyP (a.P.take 18 ++ a.root.take 18) (a.m0 ++ a.m1.take 4) a.sig) := by
  simp only [Call.accepts, Pure.run_verify]; rfl

/-- The low bytes of a word are zero. -/
theorem low_zero (l : List UInt8) (hl : l.length = 32) (k : ℕ) (hk : k ≤ 32) :
    decide (toNat l % 2 ^ (8 * (32 - k)) = 0) = Call.zeros (l.drop k) := by
  have hs := toNat_split l k (by omega)
  have hd := toNat_lt (l.drop k)
  rw [List.length_drop, hl] at hd
  rw [hl] at hs
  have h256 : (256 : ℕ) ^ (32 - k) = 2 ^ (8 * (32 - k)) := by rw [pow_mul]; rfl
  rw [h256] at hs hd
  rw [hs, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd, Bool.eq_iff_iff, decide_eq_true_iff,
    toNat_eq_zero_iff]

/-- The transition `verify`. -/
def vT : TransitionDecl := SteleSpec.contract.transitions.head (List.cons_ne_nil _ _)

/-- A `bytes32` value. -/
def W (l : List UInt8) : Value := .fixedBytes ⟨31, by decide⟩ l

set_option maxHeartbeats 4000000 in
theorem verify_runs {fork : Ethereum.Fork} {imms : Stele.Store} {evm : EVM.State}
    (hv : evm.executionEnv.weiValue = ⟨0⟩) (L : Stele.Store) (Pl Rl m0l m1l sigl : List UInt8)
    (hP : Pl.length = 32) (hR : Rl.length = 32) (hm0 : m0l.length = 32) (hm1 : m1l.length = 32)
    (hLP : L["P"]? = some (W Pl)) (hLR : L["root"]? = some (W Rl)) (hLm0 : L["m0"]? = some (W m0l))
    (hLm1 : L["m1"]? = some (W m1l)) (hLs : L["sig"]? = some (B sigl)) :
    Runs fork { contract := C, locals := L, immutables := imms } evm vT.body
      (.bool (Call.accepts ⟨Pl, Rl, m0l, m1l, sigl⟩)) := by
  simp only [W] at hLP hLR hLm0 hLm1
  rw [accepts_eq]
  dsimp only
  apply run_require (Reasoning.Theory.evalCallvalueEq_true hv)
  have z1 : decide (toNat Pl % 2 ^ 112 = 0) = _ := low_zero Pl hP 18 (by norm_num)
  have z2 : decide (toNat Rl % 2 ^ 112 = 0) = _ := low_zero Rl hR 18 (by norm_num)
  have z3 : decide (toNat m1l % 2 ^ 224 = 0) = _ := low_zero m1l hm1 4 (by norm_num)
  by_cases hz : (Call.zeros (Pl.drop 18) && Call.zeros (Rl.drop 18) && Call.zeros (m1l.drop 4)) = true
  swap
  · apply run_ite_true'; ev
    · simp only [z1, z2, z3]; revert hz; cases Call.zeros (Pl.drop 18) <;> cases Call.zeros (Rl.drop 18) <;>
        cases Call.zeros (m1l.drop 4) <;> simp
    apply run_ret'; ev
    rw [Bool.eq_false_iff.mpr hz]; rfl
  rw [hz, Bool.true_and]
  apply run_ite_false'; ev
  · simp only [Bool.and_eq_true] at hz; simp only [z1, z2, z3, hz.1.1, hz.1.2, hz.2]; rfl
  by_cases hs : sigl.length = 5646
  swap
  · apply run_ite_true'; ev
    · simp [hs]
    apply run_ret'; ev
    rw [Pure.verifyP, if_pos (Or.inr (Or.inr (show sigl.length ≠ leanSphincs.Spec.SIG from fun e ↦ hs (e.trans rfl))))]
  apply run_ite_false'; ev
  · simp [hs]
  generalize hDv : toNat (Ethereum.KEC (bs (sigl.take 18 ++ (Pl.take 18 ++ (Rl.take 18 ++
    (leanSphincs.Spec.FRAME ++ (m0l ++ m1l.take 4))))))).toList = Dv
  rw [verifyP_steps Pl Rl m0l m1l sigl hP hR hm0 hm1 hs Dv hDv]
  unfold vsteps
  slet
  apply run_let
  · apply ev_cast'; ev
    show _ = some (I Dv)
    rw [cast_u256_fb _ (kec_len _), ← hDv]
    simp only [List.drop_zero, Nat.sub_zero, List.append_nil, Fin.val_mk, Nat.reduceAdd]
    apply congrArg (fun x ↦ some (I (toNat (Ethereum.KEC (bs (sigl.take 18 ++ (Pl.take 18 ++ (Rl.take 18 ++
      (x ++ (m0l ++ m1l.take 4))))))).toList)))
    decide +kernel
  slet
  scall forsPk_returns _ _ _ _ _ (by simp; omega)
  split
  next h0 =>
    scall verifyLayer_returns' _ _ _ _ _ 5 (by simp; omega) _ h0
    apply run_ite_true'; ev
    · rfl
    apply run_ret'; ev; rfl
  next M0 h0 =>
    have l0 := vl_some_length (by norm_num) (by simp; omega) h0
    scall verifyLayer_returns' _ _ _ _ _ 5 (by simp; omega) _ h0
    apply run_ite_false'; ev
    · simp [l0]
    split
    next h1 =>
      scall verifyLayer_returns' _ _ _ _ _ 5 (by simp; omega) _ h1
      apply run_ite_true'; ev
      · rfl
      apply run_ret'; ev; rfl
    next M1 h1 =>
      have l1 := vl_some_length (by norm_num) (by simp; omega) h1
      scall verifyLayer_returns' _ _ _ _ _ 5 (by simp; omega) _ h1
      apply run_ite_false'; ev
      · simp [l1]
      split
      next h2 =>
        scall verifyLayer_returns' _ _ _ _ _ 18 (by simp; omega) _ h2
        apply run_ret'
        · apply ev_eqB
          · apply ev_var; lk
          · exact ev_cast' (ev_cast' (ev_var (by lk)) (cast_fb32 _ hR ⟨17, by decide⟩ (by decide) (by decide)))
              (cast_fb_bytes _ _ (by simp [hR]))
        have hRl : (Rl.take 18).length = 18 := by simp [hR]
        refine congrArg Value.bool ?_
        simp only [Option.getD_none, decide_eq_false_iff_not]
        intro e; rw [← e] at hRl; simp at hRl
      next M2 h2 =>
        scall verifyLayer_returns' _ _ _ _ _ 18 (by simp; omega) _ h2
        apply run_ret'
        · apply ev_eqB
          · apply ev_var; lk
          · exact ev_cast' (ev_cast' (ev_var (by lk)) (cast_fb32 _ hR ⟨17, by decide⟩ (by decide) (by decide)))
              (cast_fb_bytes _ _ (by simp [hR]))
        refine congrArg Value.bool ?_
        simp only [Option.getD_some]
        by_cases e : M2 = Rl.take 18 <;> simp [e]

end LeanSphincs.SteleProof
