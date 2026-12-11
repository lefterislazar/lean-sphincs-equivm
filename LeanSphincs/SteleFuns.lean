import LeanSphincs.SteleCommon

/-!
# Running the Stele specification: the internal functions

Each internal function of `SteleSpec.contract` returns the value of its counterpart in `LeanSphincs.Pure`.
-/

open Stele ABI
open leanSphincs.Spec (toNat be adrs chunks)

namespace LeanSphincs.SteleProof

theorem th_returns (P a x : List UInt8) :
    Returns "th" [B P, B a, B x] (B (Pure.thP P a x)) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => run_ret ?_⟩
  simp only [evalExpr?, evalPackedArgs?, bind, EvalResult.bind, pure, EvalResult.ofOption,
    Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, pack_bytes,
    String.reduceBEq, reduceIte, Bool.false_eq_true, List.append_nil]
  rw [cast_fb32 _ (kec_len _) _ (by decide)]
  simp only [bind, EvalResult.bind, EvalResult.ofOption]
  rw [cast_fb_bytes _ _ (by rw [List.length_take, kec_len]; rfl)]
  simp only [Pure.thP, List.append_assoc]; rfl

theorem adrs_returns (layer tree typ kp w2 w3 : ℕ) :
    Returns "adrs" [I layer, I tree, I typ, I kp, I w2, I w3] (B (adrs layer tree typ kp w2 w3)) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => run_ret ?_⟩
  simp only [evalExpr?, evalPackedArgs?, bind, EvalResult.bind, pure, EvalResult.ofOption,
    Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
    String.reduceBEq, reduceIte, Bool.false_eq_true, List.append_nil]
  simp only [cast_u8, cast_u32, cast_u64, cast_bytesN, pack_be, Nat.reduceAdd, be1_mod, be4_mod, be8_mod]
  simp only [adrs, List.append_assoc]; rfl

theorem chainP_succ (P value : List UInt8) (layer tree leaf i start stop : ℕ) (h : start ≤ stop) :
    Pure.chainP P layer tree leaf i value start (stop + 1) =
      Pure.thP P (adrs layer tree leanSphincs.Spec.CHAIN leaf i stop) (Pure.chainP P layer tree leaf i value start stop) := by
  simp only [Pure.chainP]
  rw [show stop + 1 - start = (stop - start) + 1 by omega, List.range'_concat, List.foldl_append,
    show start + 1 * (stop - start) = stop by omega]
  rfl

theorem chain_returns (P value : List UInt8) (layer tree leaf i start : ℕ) (hs : start ≤ 15) :
    Returns "chain" [B P, I layer, I tree, I leaf, I i, B value, I start]
      (B (Pure.chainP P layer tree leaf i value start 15)) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => ?_⟩
  let Inv : ℕ → Stele.Store → Prop := fun v L =>
    L["j"]? = some (I (15 - v)) ∧ L["value"]? = some (B (Pure.chainP P layer tree leaf i value start (15 - v))) ∧
    L["P"]? = some (B P) ∧ L["layer"]? = some (I layer) ∧ L["tree"]? = some (I tree) ∧
    L["leaf"]? = some (I leaf) ∧ L["i"]? = some (I i) ∧ v ≤ 15 - start
  refine run_for Inv (15 - start) (blk_let (v := I start) (ev_var (by lk)) ExecBlock.nil) ?_ ?_ ?_ ?_ ?_
  · refine ⟨by lk; rw [show 15 - (15 - start) = start by omega], by lk; rw [show 15 - (15 - start) = start by omega]; simp [Pure.chainP], by lk, by lk, by lk, by lk, by lk, le_refl _⟩
  · rintro L ⟨hj, -⟩
    refine (ev_lt (ev_var hj) (ev_num 15 (by norm_num))).trans ?_; rfl
  · rintro v L ⟨hj, -, -, -, -, -, -, hv⟩
    refine (ev_lt (ev_var hj) (ev_num 15 (by norm_num))).trans ?_
    congr 2; simp; omega
  · rintro v L ⟨hj, hval, hP, hl, ht, hlf, hi, hv⟩
    refine ⟨_, blk_call rfl (evs_cons (ev_var hl) (evs_cons (ev_var ht) (evs_cons (ev_num 0 (by norm_num))
      (evs_cons (ev_var hlf) (evs_cons (ev_var hi) (evs_cons (ev_var hj) evs_nil))))))
      (adrs_returns layer tree 0 leaf i (15 - (v + 1)))
      (blk_call rfl (evs_cons (ev_var (by lk)) (evs_cons (ev_var (by lk)) (evs_cons (ev_var (by lk)) evs_nil)))
      (th_returns P (adrs layer tree 0 leaf i (15 - (v + 1)))
        (Pure.chainP P layer tree leaf i value start (15 - (v + 1)))) ExecBlock.nil), _,
      blk_assign (by lk) (ev_add (ev_var (by lk)) (ev_num 1 (by norm_num))) ExecBlock.nil, ?_⟩
    have e1 : 15 - (v + 1) + 1 = 15 - v := by omega
    have e2 : Pure.thP P (adrs layer tree 0 leaf i (15 - (v + 1)))
        (Pure.chainP P layer tree leaf i value start (15 - (v + 1))) =
        Pure.chainP P layer tree leaf i value start (15 - v) := by
      rw [← e1, chainP_succ _ _ _ _ _ _ _ _ (by omega)]; rfl
    refine ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by omega⟩
  · rintro L' ⟨-, hval, -⟩
    exact run_ret (ev_var hval)

/-- The WOTS digits' number: the hash of the message under the encoding address. -/
def wotsH (P : List UInt8) (layer tree leaf : ℕ) (M sig : List UInt8) : ℕ :=
  toNat (Ethereum.KEC (bs (P ++ adrs layer tree 7 leaf 0 0 ++ M ++ sig.take 4))).toList

def wdig (h i : ℕ) : ℕ := h / 2 ^ (252 - 4 * i) % 16

theorem digitsP_eq (P : List UInt8) (layer tree leaf : ℕ) (M sig : List UInt8) :
    Pure.digitsP P layer tree leaf M (sig.take 4) =
      (List.range 36).map (wdig (wotsH P layer tree leaf M sig)) := by
  simp only [Pure.digitsP, wotsH, bs, leanSphincs.Spec.ENCODING, leanSphincs.Spec.V]
  apply List.map_congr_left; intro i _; simp only [wdig]; congr 3; omega

/-- The WOTS chain ends of the first `k` chains. -/
def wotsEnds (P : List UInt8) (layer tree leaf hh : ℕ) (sig : List UInt8) (k : ℕ) : List UInt8 :=
  ((List.range k).map fun j ↦
    Pure.chainP P layer tree leaf j (((sig.drop 4).drop (18 * j)).take 18) (wdig hh j) 15).flatten

theorem wotsEnds_succ (P : List UInt8) (layer tree leaf hh : ℕ) (sig : List UInt8) (k : ℕ) :
    wotsEnds P layer tree leaf hh sig k ++
        (Pure.chainP P layer tree leaf k ((sig.drop (4 + 18 * k)).take (22 + 18 * k - (4 + 18 * k)))
          (hh / 2 ^ (252 - 4 * k) % 16) 15 ++ []) =
      wotsEnds P layer tree leaf hh sig (k + 1) := by
  rw [wotsEnds, wotsEnds, List.range_succ, List.map_append, List.flatten_append, List.append_nil,
    show 22 + 18 * k - (4 + 18 * k) = 18 by omega]
  simp [wdig, List.drop_drop]

theorem wots_model (P M sig : List UInt8) (layer tree leaf : ℕ) (hsig : sig.length = 652) :
    Pure.wotsPkFromSigP P layer tree leaf M sig =
      if ((List.range 36).map (wdig (wotsH P layer tree leaf M sig))).sum ≠ 340 then none else
        some (Pure.thP P (adrs layer tree 1 leaf 0 0) (wotsEnds P layer tree leaf (wotsH P layer tree leaf M sig) sig 36)) := by
  rw [Pure.wotsPkFromSigP, digitsP_eq]
  have hT : leanSphincs.Spec.T = 340 := rfl
  by_cases h : ((List.range 36).map (wdig (wotsH P layer tree leaf M sig))).sum = 340
  swap
  · simp only [hT, h, ne_eq, not_false_eq_true, ite_true]
  simp only [hT, h, ne_eq, not_true_eq_false, ite_false]
  simp only [leanSphincs.Spec.W, leanSphincs.Spec.N, leanSphincs.Spec.WOTS_PK]
  refine congrArg (fun x ↦ some (Pure.thP P (adrs layer tree 1 leaf 0 0) x)) ?_
  rw [show (18 : ℕ) = 17 + 1 from rfl, LeanSphincs.Chunks.chunks_eq 17 36 _ (by rw [List.length_drop, hsig]), zipIdx_map_range,
    List.map_map, wotsEnds]
  refine congrArg List.flatten (List.map_congr_left fun j hj ↦ ?_)
  rw [List.mem_range] at hj
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

set_option maxHeartbeats 2000000 in
theorem wotsPk_returns (P M sig : List UInt8) (layer tree leaf : ℕ) (hsig : sig.length = 652) :
    Returns "wotsPk" [B P, I layer, I tree, I leaf, B M, B sig]
      (B ((Pure.wotsPkFromSigP P layer tree leaf M sig).getD [])) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => ?_⟩
  rw [wots_model P M sig layer tree leaf hsig]
  generalize hhdef : wotsH P layer tree leaf M sig = hh
  scall adrs_returns layer tree 7 leaf 0 0
  apply run_let
  · apply ev_cast'; ev
    show _ = some (I hh)
    rw [cast_u256_fb _ (kec_len _), ← hhdef]; simp only [wotsH, List.append_assoc, List.drop_zero, Nat.sub_zero, List.append_nil]
  slet
  -- the digits' sum
  let Inv1 : ℕ → Stele.Store → Prop := fun v L =>
    L["i"]? = some (I (36 - v)) ∧ L["sum"]? = some (I (((List.range (36 - v)).map (wdig hh)).sum)) ∧
    L["h"]? = some (I hh) ∧ L["P"]? = some (B P) ∧ L["layer"]? = some (I layer) ∧
    L["tree"]? = some (I tree) ∧ L["leaf"]? = some (I leaf) ∧ L["sig"]? = some (B sig) ∧ v ≤ 36
  refine run_for Inv1 36 (blk_let (v := I 0) (by ev) ExecBlock.nil) ?_ ?_ ?_ ?_ ?_
  · exact ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, le_refl _⟩
  · rintro L ⟨hi, -⟩
    refine (ev_lt (ev_var hi) (ev_num 36 (by norm_num))).trans ?_; rfl
  · rintro v L ⟨hi, -, -, -, -, -, -, -, hv⟩
    refine (ev_lt (ev_var hi) (ev_num 36 (by norm_num))).trans ?_
    rw [decide_eq_true (by omega : 36 - (v + 1) < 36)]
  · rintro v L ⟨hi, hs, hh', hP, hl, ht, hlf, hsg, hv⟩
    apply step_intro
    · bassign; exact ExecBlock.nil
    · bassign; exact ExecBlock.nil
    · have e1 : 36 - (v + 1) + 1 = 36 - v := by omega
      have e2 : ((List.range (36 - (v + 1))).map (wdig hh)).sum + hh / 2 ^ (252 - 4 * (36 - (v + 1))) % 16 =
          ((List.range (36 - v)).map (wdig hh)).sum := by
        rw [← e1, List.range_succ, List.map_append, List.sum_append]; simp [wdig]
      exact ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by omega⟩
  rintro L ⟨-, hs, hh', hP, hl, ht, hlf, hsg, -⟩
  by_cases hS : ((List.range 36).map (wdig hh)).sum = 340
  swap
  · rw [if_pos hS]
    apply run_ite_true'; ev
    · simp [hS]
    apply run_ret; ev
  rw [if_neg (not_not.mpr hS)]
  apply run_ite_false'; ev
  · simp [hS]
  slet
  let Inv2 : ℕ → Stele.Store → Prop := fun v L =>
    L["i"]? = some (I (36 - v)) ∧ L["ends"]? = some (B (wotsEnds P layer tree leaf hh sig (36 - v))) ∧
    L["h"]? = some (I hh) ∧ L["P"]? = some (B P) ∧ L["layer"]? = some (I layer) ∧
    L["tree"]? = some (I tree) ∧ L["leaf"]? = some (I leaf) ∧ L["sig"]? = some (B sig) ∧ v ≤ 36
  refine run_for Inv2 36 (blk_let (v := I 0) (by ev) ExecBlock.nil) ?_ ?_ ?_ ?_ ?_
  · exact ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, le_refl _⟩
  · rintro L ⟨hi, -⟩
    refine (ev_lt (ev_var hi) (ev_num 36 (by norm_num))).trans ?_; rfl
  · rintro v L ⟨hi, -, -, -, -, -, -, -, hv⟩
    refine (ev_lt (ev_var hi) (ev_num 36 (by norm_num))).trans ?_
    rw [decide_eq_true (by omega : 36 - (v + 1) < 36)]
  · rintro v L ⟨hi, he, hh', hP, hl, ht, hlf, hsg, hv⟩
    apply step_intro
    · have hd : hh / 2 ^ (252 - 4 * (36 - (v + 1))) % 16 ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      apply blk_call; rfl; ev
      · exact chain_returns P _ layer tree leaf _ _ hd
      bassign; exact ExecBlock.nil
    · bassign; exact ExecBlock.nil
    · have e1 : 36 - (v + 1) + 1 = 36 - v := by omega
      have e2 := wotsEnds_succ P layer tree leaf hh sig (36 - (v + 1))
      rw [e1] at e2
      exact ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by omega⟩
  rintro L ⟨-, he, hh', hP, hl, ht, hlf, hsg, -⟩
  scall adrs_returns layer tree 1 leaf 0 0
  scall th_returns P (adrs layer tree 1 leaf 0 0) (wotsEnds P layer tree leaf hh sig 36)
  apply run_ret; ev

/-- The climb's node: the hash of `x` at height `z` and offset `i`. -/
def cnode (P : List UInt8) (layer tree typ kp c height : ℕ) (z i : ℕ) (x : List UInt8) : List UInt8 :=
  Pure.thP P (adrs layer tree typ kp z (c * 2 ^ (height - z) + i)) x

/-- The first `k` steps of the climb. -/
def climbK (node : ℕ → ℕ → List UInt8 → List UInt8) (value : List UInt8) (index : ℕ) (path : List UInt8)
    (k : ℕ) : List UInt8 :=
  (List.range k).foldl (fun acc z ↦ node (z + 1) (index / 2 ^ (z + 1))
    (if index / 2 ^ z % 2 = 0 then acc ++ (path.drop (18 * z)).take 18 else (path.drop (18 * z)).take 18 ++ acc))
    value

theorem climbK_eq (node : ℕ → ℕ → List UInt8 → List UInt8) (value : List UInt8) (index height : ℕ)
    (path : List UInt8) (hp : path.length = 18 * height) :
    Pure.climbP node value index (chunks path 18) = climbK node value index path height := by
  rw [show (18 : ℕ) = 17 + 1 from rfl, LeanSphincs.Chunks.chunks_eq 17 height _ hp, Pure.climbP, zipIdx_map_range,
    List.foldl_map, climbK]

theorem climb_step (P value path : List UInt8) (layer tree typ kp c index height k : ℕ) :
    Pure.thP P (adrs layer tree typ kp (k + 1) (c * 2 ^ (height - k - 1) + index / 2 ^ (k + 1)))
      (if decide (index / 2 ^ k % 2 = 0) = true then
        climbK (cnode P layer tree typ kp c height) value index path k ++
          ((path.drop (18 * k)).take (18 * k + 18 - 18 * k) ++ [])
      else (path.drop (18 * k)).take (18 * k + 18 - 18 * k) ++
          (climbK (cnode P layer tree typ kp c height) value index path k ++ [])) =
    climbK (cnode P layer tree typ kp c height) value index path (k + 1) := by
  conv_rhs => rw [climbK, List.range_succ, List.foldl_append, ← climbK]
  simp only [List.foldl_cons, List.foldl_nil, cnode, List.append_nil, decide_eq_true_eq, Nat.sub_sub,
    Nat.add_sub_cancel_left]

set_option maxHeartbeats 2000000 in
theorem climb_returns (P value path : List UInt8) (layer tree typ kp c index height : ℕ)
    (hp : path.length = 18 * height) :
    Returns "climb" [B P, I layer, I tree, I typ, I kp, I c, B value, I index, B path]
      (B (Pure.climbP (cnode P layer tree typ kp c height) value index (chunks path 18))) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => ?_⟩
  rw [climbK_eq _ _ _ height _ hp]
  have h18 : path.length / 18 = height := by omega
  slet
  let Inv : ℕ → Stele.Store → Prop := fun v L =>
    L["z"]? = some (I (height - v)) ∧
    L["value"]? = some (B (climbK (cnode P layer tree typ kp c height) value index path (height - v))) ∧
    L["height"]? = some (I height) ∧ L["P"]? = some (B P) ∧ L["layer"]? = some (I layer) ∧
    L["tree"]? = some (I tree) ∧ L["typ"]? = some (I typ) ∧ L["kp"]? = some (I kp) ∧ L["c"]? = some (I c) ∧
    L["index"]? = some (I index) ∧ L["path"]? = some (B path) ∧ v ≤ height
  refine run_for Inv height (blk_let (v := I 0) (by ev) ExecBlock.nil) ?_ ?_ ?_ ?_ ?_
  · have e0 : height - height = 0 := Nat.sub_self _
    have ck0 : climbK (cnode P layer tree typ kp c height) value index path 0 = value := rfl
    have h18' : 18 * height / 18 = height := by omega
    refine ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, le_refl _⟩
  · rintro L ⟨hz, -, hH, -⟩
    refine (ev_lt (ev_var hz) (ev_var hH)).trans ?_; simp
  · rintro v L ⟨hz, -, hH, -, -, -, -, -, -, -, -, hv⟩
    refine (ev_lt (ev_var hz) (ev_var hH)).trans ?_
    rw [decide_eq_true (by omega : height - (v + 1) < height)]
  · rintro v L ⟨hz, hval, hH, hP, hl, ht, hty, hkp, hc, hi, hpa, hv⟩
    apply step_intro
    · blet
      bcall adrs_returns _ _ _ _ _ _
      blet
      bcall th_returns _ _ _
      exact ExecBlock.nil
    · bassign; exact ExecBlock.nil
    · have e1 : height - (v + 1) + 1 = height - v := by omega
      have e2 := climb_step P value path layer tree typ kp c index height (height - (v + 1))
      rw [e1] at e2
      exact ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by lk, by omega⟩
  rintro L ⟨-, hval, -⟩
  apply run_ret; ev

theorem forsNode_eq (P : List UInt8) (tree leaf c : ℕ) :
    Pure.forsNodeP P tree leaf c = cnode P 0 tree 3 leaf c 10 := rfl

set_option maxHeartbeats 1000000 in
theorem forsRoot_returns (P opening : List UInt8) (tree leaf s c : ℕ) (ho : opening.length = 198) :
    Returns "forsRoot" [B P, I tree, I leaf, I s, B opening, I c] (B (Pure.forsRootP P tree leaf s opening c)) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => ?_⟩
  scall adrs_returns _ _ _ _ _ _
  scall th_returns _ _ _
  scall climb_returns _ _ _ _ _ _ _ _ _ 10 (by simp [ho])
  apply run_ret'; ev
  have ht : (opening.drop 18).take (198 - 18) = opening.drop 18 := List.take_of_length_le (by simp [ho])
  simp only [Pure.forsRootP, forsNode_eq, ht, List.drop_zero, Nat.sub_zero, leanSphincs.Spec.N]
  rfl

/-- The FORS roots of the first `k` trees. -/
def forsRoots (P : List UInt8) (tree leaf bits : ℕ) (sig : List UInt8) (k : ℕ) : List UInt8 :=
  ((List.range k).map fun c ↦
    Pure.forsRootP P tree leaf (bits / 2 ^ (150 - 10 * c) % 1024) ((sig.drop (198 * c)).take 198) c).flatten

theorem forsRoots_succ (P : List UInt8) (tree leaf bits : ℕ) (sig : List UInt8) (k : ℕ) :
    forsRoots P tree leaf bits sig k ++
        (Pure.forsRootP P tree leaf (bits / 2 ^ (150 - 10 * k) % 1024)
          ((sig.drop (198 * k)).take (198 * k + 198 - 198 * k)) k ++ []) =
      forsRoots P tree leaf bits sig (k + 1) := by
  rw [forsRoots, forsRoots, List.range_succ, List.map_append, List.flatten_append, List.append_nil,
    show 198 * k + 198 - 198 * k = 198 by omega]
  simp

theorem zip_map_range {α β : Type} (n : ℕ) (f : ℕ → α) (g : ℕ → β) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i ↦ (f i, g i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2; simp

theorem fors_model (P sig : List UInt8) (tree leaf bits : ℕ) (hs : sig.length = 3168) :
    Pure.forsPkFromSigP P tree leaf ((List.range 16).map fun c ↦ bits / 2 ^ (150 - 10 * c) % 1024) sig =
      Pure.thP P (adrs 0 tree 4 leaf 0 0) (forsRoots P tree leaf bits sig 16) := by
  rw [Pure.forsPkFromSigP, show (leanSphincs.Spec.A + 1) * leanSphincs.Spec.N = 197 + 1 from rfl,
    LeanSphincs.Chunks.chunks_eq 197 16 _ (by rw [hs]), zip_map_range, zipIdx_map_range, List.map_map]
  rfl

set_option maxHeartbeats 2000000 in
theorem forsPk_returns (P sig : List UInt8) (tree leaf bits : ℕ) (hs : sig.length = 3168) :
    Returns "forsPk" [B P, I tree, I leaf, I bits, B sig]
      (B (Pure.forsPkFromSigP P tree leaf ((List.range 16).map fun c ↦ bits / 2 ^ (150 - 10 * c) % 1024) sig)) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => ?_⟩
  rw [fors_model P sig tree leaf bits hs]
  slet
  let Inv : ℕ → Stele.Store → Prop := fun v L =>
    L["c"]? = some (I (16 - v)) ∧ L["roots"]? = some (B (forsRoots P tree leaf bits sig (16 - v))) ∧
    L["P"]? = some (B P) ∧ L["tree"]? = some (I tree) ∧ L["leaf"]? = some (I leaf) ∧
    L["bits"]? = some (I bits) ∧ L["sig"]? = some (B sig) ∧ v ≤ 16
  refine run_for Inv 16 (blk_let (v := I 0) (by ev) ExecBlock.nil) ?_ ?_ ?_ ?_ ?_
  · exact ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, le_refl _⟩
  · rintro L ⟨hc, -⟩
    refine (ev_lt (ev_var hc) (ev_num 16 (by norm_num))).trans ?_; rfl
  · rintro v L ⟨hc, -, -, -, -, -, -, hv⟩
    refine (ev_lt (ev_var hc) (ev_num 16 (by norm_num))).trans ?_
    rw [decide_eq_true (by omega : 16 - (v + 1) < 16)]
  · rintro v L ⟨hc, hr, hP, ht, hl, hb, hsg, hv⟩
    apply step_intro
    · apply blk_call; rfl; ev
      · exact forsRoot_returns _ _ _ _ _ _ (by simp [hs]; omega)
      bassign; exact ExecBlock.nil
    · bassign; exact ExecBlock.nil
    · have e1 : 16 - (v + 1) + 1 = 16 - v := by omega
      have e2 := forsRoots_succ P tree leaf bits sig (16 - (v + 1))
      rw [e1] at e2
      exact ⟨by lk, by lk, by lk, by lk, by lk, by lk, by lk, by omega⟩
  rintro L ⟨-, hr, hP, ht, hl, -⟩
  scall adrs_returns _ _ _ _ _ _
  scall th_returns _ _ _
  apply run_ret; ev

theorem thP_length (P a x : List UInt8) : (Pure.thP P a x).length = 18 := by
  rw [Pure.thP, List.length_take, kec_len]; rfl

theorem wots_some_length {P M sig pk : List UInt8} {layer tree leaf : ℕ} (hsig : sig.length = 652)
    (h : Pure.wotsPkFromSigP P layer tree leaf M sig = some pk) : pk.length = 18 := by
  rw [wots_model P M sig layer tree leaf hsig] at h
  split_ifs at h; cases h; exact thP_length _ _ _

theorem wotsPk_returns' (P M sig : List UInt8) (layer tree leaf : ℕ) (hsig : sig.length = 652) (r : Option (List UInt8))
    (hr : Pure.wotsPkFromSigP P layer tree leaf M sig = r) :
    Returns "wotsPk" [B P, I layer, I tree, I leaf, B M, B sig] (B (r.getD [])) :=
  hr ▸ wotsPk_returns P M sig layer tree leaf hsig

/-- The tree and the leaf of `index` at `layer`, under a tree of height `h`. -/
def vTree (index layer h : ℕ) : ℕ := index / 2 ^ (5 * layer) / 2 ^ h
def vLeaf (index layer h : ℕ) : ℕ := index / 2 ^ (5 * layer) % 2 ^ h

set_option maxHeartbeats 2000000 in
theorem verifyLayer_returns (P M sig : List UInt8) (index layer h : ℕ) (hs : sig.length = 652 + 18 * h) :
    Returns "verifyLayer" [B P, I index, I layer, B M, B sig]
      (B (((Pure.wotsPkFromSigP P layer (vTree index layer h) (vLeaf index layer h) M (sig.take 652)).map
        fun pk ↦ Pure.climbP (cnode P layer (vTree index layer h) 2 0 0 h) pk (vLeaf index layer h)
          (chunks (sig.drop 652) 18)).getD [])) := by
  refine ⟨_, rfl, _, rfl, fun fork imms evm => ?_⟩
  have hh : (sig.length - 652) / 18 = h := by omega
  have hw652 : (sig.take 652).length = 652 := by simp [hs]
  rcases hw : Pure.wotsPkFromSigP P layer (vTree index layer h) (vLeaf index layer h) M (sig.take 652) with _ | pk
  · slet; slet; slet; slet
    scall wotsPk_returns' _ _ _ _ _ _ (by simpa using hw652) _ (by simpa [hh, vTree, vLeaf] using hw)
    apply run_ite_true'; ev
    · rfl
    apply run_ret'; ev
    rfl
  · have hpk := wots_some_length hw652 hw
    slet; slet; slet; slet
    scall wotsPk_returns' _ _ _ _ _ _ (by simpa using hw652) _ (by simpa [hh, vTree, vLeaf] using hw)
    apply run_ite_false'; ev
    · simp [hpk]
    scall climb_returns _ _ _ _ _ _ _ _ _ ((sig.length - 652) / 18) (by simp; omega)
    apply run_ret'; ev
    simp only [Option.map_some, Option.getD_some, vTree, vLeaf]
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by norm_num),
      List.take_of_length_le (le_of_eq (by rw [List.length_drop, hs, Nat.add_sub_cancel_left]))]

end LeanSphincs.SteleProof
