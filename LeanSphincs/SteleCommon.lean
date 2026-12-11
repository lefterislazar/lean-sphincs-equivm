import LeanSphincs.Spec
import LeanSphincs.TraceMain
import Reasoning.SteleBody

/-!
# Running the Stele specification: the common machinery

The values of the specification are `B l` (a `bytes` value with the bytes `l`) and `I k` (an `int` value
of the natural `k`). `Runs` says a list of statements returns one value and leaves the EVM state as it
was (the functions here are pure); `Returns f args v` says the internal function `f` does that.

The lemmas `ev_*` evaluate one expression constructor each; `run_*` and `blk_*` execute one statement
each; `run_for` runs a `for` loop through `Reasoning.Theory.execFor_var`; `lk` finds a local in a chain
of `insert`s from the hypotheses.
-/

open Stele ABI
open leanSphincs.Spec (toNat be adrs chunks)

namespace LeanSphincs.SteleProof

variable {fork : Ethereum.Fork}

abbrev cfg := SteleSpec.config
abbrev C := SteleSpec.contract

def bs (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def B (l : List UInt8) : Value := .bytes (bs l)
def I (k : ℕ) : Value := .int (k : Int)

theorem bs_toList (l : List UInt8) : (bs l).toList = l := by
  rw [EVM.byteArray_toList_eq_data]; rfl

/-- The statements return `v` (and leave the EVM state as it was). -/
def Runs (fork : Ethereum.Fork) (st : Frame) (evm : EVM.State) (stmts : List Stmt) (v : Value) : Prop :=
  ∃ s', ExecBlock fork cfg st evm stmts (.returned s' evm (some [v]))

/-- An internal function returns `v` on arguments `vals`, leaving the EVM state. -/
def Returns (f : Ident) (vals : List Value) (v : Value) : Prop :=
  ∃ callee, lookupCallable? C f = some callee ∧ ∃ L, bindParams? callee.params vals = some L ∧
    ∀ (fork : Ethereum.Fork) (imms : Stele.Store) (evm : EVM.State),
      Runs fork { contract := C, locals := L, immutables := imms } evm callee.body v

theorem run_let {st : Frame} {evm : EVM.State} {x : Ident} {ty : Option ABIType} {e : Expr} {v w : Value}
    {rest : List Stmt} (he : evalExpr? cfg st evm e = .ok v)
    (h : Runs fork {st with locals := st.locals.insert x v} evm rest w) :
    Runs fork st evm (.letDecl x ty e :: rest) w := by
  obtain ⟨s', h⟩ := h; exact ⟨s', ExecBlock.consNormal (ExecStmt.letDecl he) h⟩

theorem run_ret {st : Frame} {evm : EVM.State} {e : Expr} {v : Value} {rest : List Stmt}
    (he : evalExpr? cfg st evm e = .ok v) : Runs fork st evm (.return [e] :: rest) v :=
  ⟨st, ExecBlock.consReturn (ExecStmt.return (by simp only [evalExprs?, he, bind, EvalResult.bind, pure]))⟩

theorem run_assign {st : Frame} {evm : EVM.State} {x : Ident} {e : Expr} {v old w : Value}
    {rest : List Stmt} (hx : st.locals[x]? = some old)
    (he : evalExpr? cfg st evm e = .ok v)
    (h : Runs fork {st with locals := st.locals.insert x v} evm rest w) :
    Runs fork st evm (.assign .localVar { base := x, steps := [] } e :: rest) w := by
  obtain ⟨s', h⟩ := h
  refine ⟨s', ExecBlock.consNormal (ExecStmt.assign (Or.inl rfl) he ?_) h⟩
  simp only [assignStorageRef?, Std.HashMap.get?_eq_getElem?, hx, updateLocalPath?, bind, EvalResult.bind, pure]

theorem run_call {st : Frame} {evm : EVM.State} {f x : Ident} {args : List Expr} {vals : List Value}
    {v w : Value} {rest : List Stmt} (hC : st.contract = C)
    (hargs : evalExprs? cfg st evm args = .ok vals) (hf : Returns f vals v)
    (h : Runs fork {st with locals := st.locals.insert x v} evm rest w) :
    Runs fork st evm (.internalCall f args x :: rest) w := by
  obtain ⟨callee, hl, L, hb, hbody⟩ := hf
  obtain ⟨s', hs⟩ := hbody fork st.immutables evm
  obtain ⟨s'', h⟩ := h
  have hs' : ExecFuncBody fork cfg { st with locals := L } evm callee.body (.returned s' evm (some [v])) := by
    have hfr : ({ st with locals := L } : Frame) = { contract := C, locals := L, immutables := st.immutables } := by
      rw [← hC]
    rw [hfr]; exact ExecFuncBody.execBlockRet hs
  exact ⟨s'', ExecBlock.consNormal (stele' := resumeAfterInternalCall st x (some [v]))
    (ExecStmt.internalCallReturn hargs (by rw [hC]; exact hl) hb hs') h⟩

/-- The same as `run_call`, for a body that is `ExecBlock` all the way (a loop body). -/
theorem blk_call {st : Frame} {evm : EVM.State} {f x : Ident} {args : List Expr} {vals : List Value}
    {v : Value} {rest : List Stmt} {r : ExecResult} (hC : st.contract = C)
    (hargs : evalExprs? cfg st evm args = .ok vals) (hf : Returns f vals v)
    (h : ExecBlock fork cfg {st with locals := st.locals.insert x v} evm rest r) :
    ExecBlock fork cfg st evm (.internalCall f args x :: rest) r := by
  obtain ⟨callee, hl, L, hb, hbody⟩ := hf
  obtain ⟨s', hs⟩ := hbody fork st.immutables evm
  have hs' : ExecFuncBody fork cfg { st with locals := L } evm callee.body (.returned s' evm (some [v])) := by
    have hfr : ({ st with locals := L } : Frame) = { contract := C, locals := L, immutables := st.immutables } := by
      rw [← hC]
    rw [hfr]; exact ExecFuncBody.execBlockRet hs
  exact ExecBlock.consNormal (stele' := resumeAfterInternalCall st x (some [v]))
    (ExecStmt.internalCallReturn hargs (by rw [hC]; exact hl) hb hs') h

theorem blk_assign {st : Frame} {evm : EVM.State} {x : Ident} {e : Expr} {v old : Value}
    {rest : List Stmt} {r : ExecResult} (hx : st.locals[x]? = some old)
    (he : evalExpr? cfg st evm e = .ok v)
    (h : ExecBlock fork cfg {st with locals := st.locals.insert x v} evm rest r) :
    ExecBlock fork cfg st evm (.assign .localVar { base := x, steps := [] } e :: rest) r := by
  refine ExecBlock.consNormal (ExecStmt.assign (Or.inl rfl) he ?_) h
  simp only [assignStorageRef?, Std.HashMap.get?_eq_getElem?, hx, updateLocalPath?, bind, EvalResult.bind, pure]

theorem blk_let {st : Frame} {evm : EVM.State} {x : Ident} {ty : Option ABIType} {e : Expr} {v : Value}
    {rest : List Stmt} {r : ExecResult}
    (he : evalExpr? cfg st evm e = .ok v)
    (h : ExecBlock fork cfg {st with locals := st.locals.insert x v} evm rest r) :
    ExecBlock fork cfg st evm (.letDecl x ty e :: rest) r :=
  ExecBlock.consNormal (ExecStmt.letDecl he) h

/-- A `for` loop over locals: run `init`, then the loop by `execFor_var`, then the rest. -/
theorem run_for {imms : Stele.Store} {evm : EVM.State} {L L1 : Stele.Store} {init post body rest : List Stmt}
    {cond : Expr} {w : Value} (Inv : ℕ → Stele.Store → Prop) (v0 : ℕ)
    (hinit : ExecBlock fork cfg { contract := C, locals := L, immutables := imms } evm init
      (.ok { contract := C, locals := L1, immutables := imms } evm))
    (hI : Inv v0 L1)
    (hfalse : ∀ L, Inv 0 L →
        evalExpr? cfg { contract := C, locals := L, immutables := imms } evm cond = .ok (.bool false))
    (htrue : ∀ v L, Inv (v + 1) L →
        evalExpr? cfg { contract := C, locals := L, immutables := imms } evm cond = .ok (.bool true))
    (hstep : ∀ v L, Inv (v + 1) L →
        ∃ L1, ExecBlock fork cfg { contract := C, locals := L, immutables := imms } evm body
                (.ok { contract := C, locals := L1, immutables := imms } evm) ∧
              ∃ L', ExecBlock fork cfg { contract := C, locals := L1, immutables := imms } evm post
                (.ok { contract := C, locals := L', immutables := imms } evm) ∧ Inv v L')
    (hrest : ∀ L', Inv 0 L' → Runs fork { contract := C, locals := L', immutables := imms } evm rest w) :
    Runs fork { contract := C, locals := L, immutables := imms } evm (.for init cond post body :: rest) w := by
  obtain ⟨L', hl, hi⟩ := Reasoning.Theory.execFor_var Inv hfalse htrue hstep v0 L1 hI
  obtain ⟨s', h⟩ := hrest L' hi
  exact ⟨s', ExecBlock.consNormal (ExecStmt.for hinit hl) h⟩

theorem pack_fb (n : Fin 32) (l : List UInt8) (hl : l.length = n.val + 1) :
    encodePackedValue? .bytes (.fixedBytes n l) = some l := by
  simp only [encodePackedValue?, hl, fixedBytesSize, if_true]

theorem pack_bytes (l : List UInt8) : encodePackedValue? .bytes (B l) = some l := by
  simp only [encodePackedValue?, B, bs_toList]

theorem kec_len (b : ByteArray) : (Ethereum.KEC b).toList.length = 32 := by
  rw [EVM.byteArray_toList_eq_data, Array.length_toList, ByteArray.size_data, Reasoning.Theory.keccak_size]

/-- `bytesN(x)` of a `bytes32` value, `N < 32`: its first `N` bytes. -/
theorem cast_fb32 (l : List UInt8) (hl : l.length = 32) (n : Fin 32) (hn : n.val ≠ 31) (h31 : 31 < 32) :
    castValue? (.fixedBytes ⟨31, h31⟩ l) (.elem (.bytes n)) = some (.fixedBytes n (l.take (n.val + 1))) := by
  rw [castValue_fixedBytes_resize (fun h => hn (by rw [h])) (by rw [hl]; rfl), resizeBytesRight_of_le]
  · rfl
  · rw [hl, fixedBytesSize]; omega

/-- `bytes(x)` of a fixed-size value. -/
theorem cast_fb_bytes (l : List UInt8) (n : Fin 32) (hl : l.length = n.val + 1) :
    castValue? (.fixedBytes n l) .bytes = some (B l) :=
  castValue_fixedBytes_bytes (by rw [hl]; rfl)

/-- Look a local up in a chain of `insert`s, from the hypotheses. -/
macro "lk" : tactic => `(tactic| (simp only [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty,
  String.reduceBEq, reduceIte, Bool.false_eq_true, beq_self_eq_true, *]; try rfl))

/-- `lk` that fails unless it closes the goal. -/
macro "lks" : tactic => `(tactic| focus (lk; done))

/-! ### Evaluating expressions, one constructor at a time -/

section Eval
variable {st : Frame} {evm : EVM.State}

theorem ev_var {x : Ident} {v : Value} (h : st.locals[x]? = some v) : evalExpr? cfg st evm (.var x) = .ok v := by
  simp only [evalExpr?, Std.HashMap.get?_eq_getElem?, h, EvalResult.ofOption]

theorem ev_lit (z : Int) : evalExpr? cfg st evm (.intLit z) = .ok (.int z) := by simp only [evalExpr?, pure]

theorem ev_num (n : ℕ) {z : Int} (h : z = n) : evalExpr? cfg st evm (.intLit z) = .ok (I n) := by
  rw [ev_lit, h]; rfl

theorem ev_bytesLit (b : ByteArray) : evalExpr? cfg st evm (.bytesLit b) = .ok (.bytes b) := by
  simp only [evalExpr?, pure]

theorem int_ofNat (n : ℕ) [n.AtLeastTwo] : Value.int (OfNat.ofNat n) = I (OfNat.ofNat n) := rfl
theorem int_zero : Value.int 0 = I 0 := rfl
theorem int_one : Value.int 1 = I 1 := rfl

theorem ev_bin {op : BinaryOp} {e1 e2 : Expr} {a b : Value} (hop : op ≠ .and ∧ op ≠ .or)
    (h1 : evalExpr? cfg st evm e1 = .ok a) (h2 : evalExpr? cfg st evm e2 = .ok b) :
    evalExpr? cfg st evm (.binary op e1 e2) = evalBinaryOp? op a b := by
  cases op <;> simp_all [evalExpr?, bind, EvalResult.bind]

theorem ev_cast {e : Expr} {v : Value} {ty : StorageType} (h : evalExpr? cfg st evm e = .ok v) :
    evalExpr? cfg st evm (.cast e ty) = EvalResult.ofOption .typeError (castValue? v ty) := by
  simp only [evalExpr?, h, bind, EvalResult.bind]

theorem ev_cast' {e : Expr} {v w : Value} {ty : StorageType} (h : evalExpr? cfg st evm e = .ok v)
    (hc : castValue? v ty = some w) : evalExpr? cfg st evm (.cast e ty) = .ok w := by
  rw [ev_cast h, hc]; rfl

theorem ev_kec {e : Expr} {l : List UInt8} (h : evalExpr? cfg st evm e = .ok (B l)) :
    evalExpr? cfg st evm (.keccak256 e) = .ok (.fixedBytes ⟨31, by decide⟩ (Ethereum.KEC (bs l)).toList) := by
  simp only [evalExpr?, h, bind, EvalResult.bind, B, pure]

theorem ev_packed {args : List (ABIType × Expr)} {l : List UInt8}
    (h : evalPackedArgs? cfg st evm args = .ok l) :
    evalExpr? cfg st evm (.abiEncodePacked args) = .ok (B l) := by
  simp only [evalExpr?, h, bind, EvalResult.bind, B, pure, bs]

theorem pk_nil : evalPackedArgs? cfg st evm [] = .ok [] := by simp only [evalPackedArgs?, pure]

theorem pk_cons {ty : ABIType} {e : Expr} {rest : List (ABIType × Expr)} {v : Value} {l r : List UInt8}
    (h : evalExpr? cfg st evm e = .ok v) (hp : encodePackedValue? ty v = some l)
    (hr : evalPackedArgs? cfg st evm rest = .ok r) :
    evalPackedArgs? cfg st evm ((ty, e) :: rest) = .ok (l ++ r) := by
  rw [evalPackedArgs?]; simp only [h, hp, hr, bind, EvalResult.bind, EvalResult.ofOption, pure]

theorem ev_slice {eb es ee : Expr} {l : List UInt8} {a b : ℕ}
    (hb : evalExpr? cfg st evm eb = .ok (B l)) (hs : evalExpr? cfg st evm es = .ok (I a))
    (he : evalExpr? cfg st evm ee = .ok (I b)) (hab : a ≤ b) (hbl : b ≤ l.length) :
    evalExpr? cfg st evm (.bytesSlice eb es ee) = .ok (B ((l.drop a).take (b - a))) := by
  have hsz : (bs l).size = l.length := by simp [bs, ByteArray.size]
  simp only [evalExpr?, hb, hs, he, bind, EvalResult.bind, B, I, sliceBytes?, Int.toNat_natCast, hsz]
  rw [if_neg (by simp), if_neg (by simp only [hsz, Bool.or_eq_true, decide_eq_true_eq]; omega)]
  congr 2
  apply ByteArray.ext
  simp [bs, ByteArray.extract, ByteArray.copySlice, List.take_drop]

theorem ev_len {x : Ident} {l : List UInt8} (h : st.locals[x]? = some (B l)) :
    evalExpr? cfg st evm (.arrayLength .localVar { base := x, steps := [] }) = .ok (I l.length) := by
  simp only [evalExpr?, Std.HashMap.get?_eq_getElem?, h, readLocalPath?, bind, EvalResult.bind, pure, B, I]
  simp [bs, ByteArray.size]

theorem ev_ite {c e1 e2 : Expr} {b : Bool} (hc : evalExpr? cfg st evm c = .ok (.bool b)) :
    evalExpr? cfg st evm (.ite c e1 e2) = if b then evalExpr? cfg st evm e1 else evalExpr? cfg st evm e2 := by
  cases b <;> simp only [evalExpr?, hc, bind, EvalResult.bind] <;> rfl

theorem evs_nil : evalExprs? cfg st evm [] = .ok [] := by simp only [evalExprs?, pure]

theorem evs_cons {e : Expr} {es : List Expr} {v : Value} {vs : List Value}
    (h : evalExpr? cfg st evm e = .ok v) (hs : evalExprs? cfg st evm es = .ok vs) :
    evalExprs? cfg st evm (e :: es) = .ok (v :: vs) := by
  simp only [evalExprs?, h, hs, bind, EvalResult.bind, pure]

end Eval

/-! ### Arithmetic on naturals -/

theorem op_add (a b : ℕ) : evalBinaryOp? .add (I a) (I b) = .ok (I (a + b)) := by
  simp only [evalBinaryOp?, I]; push_cast; rfl
theorem op_sub (a b : ℕ) (h : b ≤ a) : evalBinaryOp? .sub (I a) (I b) = .ok (I (a - b)) := by
  simp only [evalBinaryOp?, I]; rw [Nat.cast_sub h]
theorem op_mul (a b : ℕ) : evalBinaryOp? .mul (I a) (I b) = .ok (I (a * b)) := by
  simp only [evalBinaryOp?, I]; push_cast; rfl
theorem op_div (a b : ℕ) (h : 0 < b) : evalBinaryOp? .div (I a) (I b) = .ok (I (a / b)) := by
  simp only [evalBinaryOp?, I]; rw [if_neg (by omega)]; push_cast; rfl
theorem op_mod (a b : ℕ) (h : 0 < b) : evalBinaryOp? .mod (I a) (I b) = .ok (I (a % b)) := by
  simp only [evalBinaryOp?, I]; rw [if_neg (by omega)]; push_cast; rfl
theorem op_exp (a b : ℕ) : evalBinaryOp? .exp (I a) (I b) = .ok (I (a ^ b)) := by
  simp only [evalBinaryOp?, I]; rw [if_neg (by omega)]; push_cast; rfl
theorem op_lt (a b : ℕ) : evalBinaryOp? .lt (I a) (I b) = .ok (.bool (decide (a < b))) := by
  simp [evalBinaryOp?, I]
theorem beqI (a b : ℕ) : (I a == I b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, I, Value.int.injEq, Nat.cast_inj, not_false_eq_true]

theorem op_eq (a b : ℕ) : evalBinaryOp? .eq (I a) (I b) = .ok (.bool (decide (a = b))) := by
  rw [← beqI]; rfl
theorem op_ne (a b : ℕ) : evalBinaryOp? .ne (I a) (I b) = .ok (.bool (!decide (a = b))) := by
  rw [← beqI]; rfl

theorem bs_inj {x y : List UInt8} (h : bs x = bs y) : x = y := by
  have hh := congrArg ByteArray.toList h
  rwa [bs_toList, bs_toList] at hh

theorem op_eqB (x y : List UInt8) : evalBinaryOp? .eq (B x) (B y) = .ok (.bool (decide (x = y))) := by
  simp only [evalBinaryOp?, B]; congr 2
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, Value.bytes.injEq]; exact fun e => h (bs_inj e)

section EvalOps
variable {st : Frame} {evm : EVM.State} {e1 e2 : Expr} {a b : ℕ}

theorem ev_add (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) :
    evalExpr? cfg st evm (.binary .add e1 e2) = .ok (I (a + b)) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_add]
theorem ev_sub (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) (h : b ≤ a) :
    evalExpr? cfg st evm (.binary .sub e1 e2) = .ok (I (a - b)) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_sub _ _ h]
theorem ev_mul (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) :
    evalExpr? cfg st evm (.binary .mul e1 e2) = .ok (I (a * b)) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_mul]
theorem ev_div (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) (h : 0 < b) :
    evalExpr? cfg st evm (.binary .div e1 e2) = .ok (I (a / b)) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_div _ _ h]
theorem ev_mod (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) (h : 0 < b) :
    evalExpr? cfg st evm (.binary .mod e1 e2) = .ok (I (a % b)) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_mod _ _ h]
theorem ev_exp (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) :
    evalExpr? cfg st evm (.binary .exp e1 e2) = .ok (I (a ^ b)) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_exp]
theorem ev_lt (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) :
    evalExpr? cfg st evm (.binary .lt e1 e2) = .ok (.bool (decide (a < b))) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_lt]
theorem ev_eq (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) :
    evalExpr? cfg st evm (.binary .eq e1 e2) = .ok (.bool (decide (a = b))) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_eq]
theorem ev_ne (h1 : evalExpr? cfg st evm e1 = .ok (I a)) (h2 : evalExpr? cfg st evm e2 = .ok (I b)) :
    evalExpr? cfg st evm (.binary .ne e1 e2) = .ok (.bool (!decide (a = b))) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_ne]
theorem ev_eqB {x y : List UInt8} (h1 : evalExpr? cfg st evm e1 = .ok (B x)) (h2 : evalExpr? cfg st evm e2 = .ok (B y)) :
    evalExpr? cfg st evm (.binary .eq e1 e2) = .ok (.bool (decide (x = y))) := by
  rw [ev_bin ⟨by decide, by decide⟩ h1 h2, op_eqB]

end EvalOps

theorem fromBE_eq (l : List UInt8) : Ethereum.fromBytesBigEndian l = toNat l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [spec_toNat_append, ← ih]
    simp only [Ethereum.fromBytesBigEndian, Function.comp_apply, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, Ethereum.fromBytes']
    rw [UInt8.toFin_val]; ring

theorem toBytesBE_toNat (u : EVM.Word) : toNat u.toBytesBE = u.toNat := by
  rw [← fromBE_eq]; exact EVM.Word.fromBytesBigEndian_toBytesBE u

theorem wbe (w k : ℕ) (hw : w ≤ 32) : (EVM.Word.ofNat k).toBytesBE.drop (32 - w) = be w k := by
  apply toNat_inj (by rw [List.length_drop, EVM.Word.toBytesBE_length, be_length]; omega)
  have hs := toNat_split (EVM.Word.ofNat k).toBytesBE (32 - w) (by rw [EVM.Word.toBytesBE_length]; omega)
  have hl := toNat_lt ((EVM.Word.ofNat k).toBytesBE.drop (32 - w))
  rw [List.length_drop, EVM.Word.toBytesBE_length, show 32 - (32 - w) = w by omega] at hl
  rw [toBytesBE_toNat, EVM.Word.toBytesBE_length, show 32 - (32 - w) = w by omega] at hs
  rw [toNat_be]
  have hk : (EVM.Word.ofNat k).toNat = k % 2 ^ 256 := rfl
  have h256 : 256 ^ w ∣ 2 ^ 256 := by
    rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mod_of_dvd k h256, ← hk, hs, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]


theorem be_mod (m k : ℕ) : be m (k % 2 ^ (8 * m)) = be m k := by
  apply toNat_inj (by rw [be_length, be_length])
  rw [toNat_be, toNat_be, show (256 : ℕ) ^ m = 2 ^ (8 * m) by rw [pow_mul]; rfl, Nat.mod_mod]

/-- `bytesN(k)`: the low `N` bytes of `k`, big-endian. -/
theorem cast_bytesN (n : Fin 32) (k : ℕ) :
    castValue? (I k) (.elem (.bytes n)) = some (.fixedBytes n (be (n.val + 1) k)) := by
  simp only [I, castValue?]
  rw [if_neg (by omega), Int.toNat_natCast, wbe _ _ (by omega)]

/-- `uintW(k)`: `k` modulo `2^W`. -/
theorem cast_uint (w : ℕ) (h : 0 < w ∧ w ≤ 256 ∧ w % 8 = 0) (k : ℕ) :
    castValue? (I k) (.elem (.int (.uint ⟨w, h⟩))) = some (I (k % 2 ^ w)) := by
  rw [I, castValue_int]
  simp only [normalizeInt, I, EVM.twoPow]
  norm_cast

theorem cast_u8 (h) (k : ℕ) : castValue? (I k) (.elem (.int (.uint ⟨8, h⟩))) = some (I (k % 2 ^ 8)) :=
  cast_uint 8 h k
theorem cast_u32 (h) (k : ℕ) : castValue? (I k) (.elem (.int (.uint ⟨32, h⟩))) = some (I (k % 2 ^ 32)) :=
  cast_uint 32 h k
theorem cast_u64 (h) (k : ℕ) : castValue? (I k) (.elem (.int (.uint ⟨64, h⟩))) = some (I (k % 2 ^ 64)) :=
  cast_uint 64 h k

theorem pack_be (n : Fin 32) (k : ℕ) :
    encodePackedValue? .bytes (.fixedBytes n (be (n.val + 1) k)) = some (be (n.val + 1) k) :=
  pack_fb n _ (be_length _ _)

theorem be1_mod (k : ℕ) : be 1 (k % 2 ^ 8) = be 1 k := be_mod 1 k
theorem be4_mod (k : ℕ) : be 4 (k % 2 ^ 32) = be 4 k := be_mod 4 k
theorem be8_mod (k : ℕ) : be 8 (k % 2 ^ 64) = be 8 k := be_mod 8 k


/-- `uint256(x)` of a `bytes32` value: its big-endian number. -/
theorem cast_u256_fb (l : List UInt8) (hl : l.length = 32) (h31 : 31 < 32) (hw) :
    castValue? (.fixedBytes ⟨31, h31⟩ l) (.elem (.int (.uint ⟨256, hw⟩))) = some (I (toNat l)) := by
  simp only [castValue?, fixedBytesToNat?, fixedBytesValid, hl, fixedBytesSize]
  simp [fromBE_eq, I]

theorem run_ite_true {st : Frame} {evm : EVM.State} {c : Expr} {thenB elseB rest : List Stmt} {v : Value}
    (hc : evalExpr? cfg st evm c = .ok (.bool true)) (h : Runs fork st evm thenB v) :
    Runs fork st evm (.ite c thenB elseB :: rest) v := by
  obtain ⟨s', h⟩ := h; exact ⟨s', ExecBlock.consReturn (ExecStmt.iteTrue hc h)⟩

theorem run_ite_false {st : Frame} {evm : EVM.State} {c : Expr} {thenB rest : List Stmt} {v : Value}
    (hc : evalExpr? cfg st evm c = .ok (.bool false)) (h : Runs fork st evm rest v) :
    Runs fork st evm (.ite c thenB [] :: rest) v := by
  obtain ⟨s', h⟩ := h; exact ⟨s', ExecBlock.consNormal (ExecStmt.iteFalse hc ExecBlock.nil) h⟩

theorem zipIdx_map_range {α : Type} (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).zipIdx = (List.range n).map fun i ↦ (f i, i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2; simp

theorem B_nil : B [] = .bytes ByteArray.empty := rfl

theorem ev_nat {st : Frame} {evm : EVM.State} (n : ℕ) :
    evalExpr? cfg st evm (.intLit (Int.ofNat n)) = .ok (I n) := by
  rw [ev_lit]; rfl

theorem ev_iteB {st : Frame} {evm : EVM.State} {c e1 e2 : Expr} {b : Bool} {l1 l2 : List UInt8}
    (hc : evalExpr? cfg st evm c = .ok (.bool b)) (h1 : evalExpr? cfg st evm e1 = .ok (B l1))
    (h2 : evalExpr? cfg st evm e2 = .ok (B l2)) :
    evalExpr? cfg st evm (.ite c e1 e2) = .ok (B (if b then l1 else l2)) := by
  rw [ev_ite hc]; cases b <;> simp [h1, h2]

theorem ev_or {st : Frame} {evm : EVM.State} {e1 e2 : Expr} {b1 b2 : Bool}
    (h1 : evalExpr? cfg st evm e1 = .ok (.bool b1)) (h2 : evalExpr? cfg st evm e2 = .ok (.bool b2)) :
    evalExpr? cfg st evm (.binary .or e1 e2) = .ok (.bool (b1 || b2)) := by
  cases b1 <;> cases b2 <;> simp [evalExpr?, h1, h2, bind, EvalResult.bind, pure]

theorem ev_boolLit {st : Frame} {evm : EVM.State} (b : Bool) : evalExpr? cfg st evm (.boolLit b) = .ok (.bool b) := by
  simp only [evalExpr?, pure]

theorem pack_raw (ba : ByteArray) : encodePackedValue? .bytes (.bytes ba) = some ba.toList := by
  simp only [encodePackedValue?]

theorem run_require {st : Frame} {evm : EVM.State} {c : Expr} {rest : List Stmt} {v : Value}
    (hc : evalExpr? cfg st evm c = .ok (.bool true)) (h : Runs fork st evm rest v) :
    Runs fork st evm (.require c :: rest) v := by
  obtain ⟨s', h⟩ := h; exact ⟨s', ExecBlock.consNormal (ExecStmt.requireTrue hc) h⟩

open Lean Elab Tactic Meta in
/-- Evaluate an integer literal `Expr.intLit n` to `I n`. -/
elab "ev_int" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "ev_int: not an equation"
  let e := lhs.getAppArgs.back!
  unless e.isAppOfArity ``Stele.Expr.intLit 1 do throwError "ev_int: not a literal"
  let z := e.appArg!
  unless z.isAppOfArity ``OfNat.ofNat 3 do throwError "ev_int: not a numeral"
  let some n := (z.getArg! 1).rawNatLit? | throwError "ev_int: not a numeral"
  evalTactic (← `(tactic| exact ev_num $(quote n) (by norm_num)))

/-- Evaluate an expression (or a list of them, or packed arguments) forward, its value left open. -/
syntax "ev" : tactic
macro_rules
  | `(tactic| ev) => `(tactic| first
    | (apply ev_var; lks)
    | ev_int
    | (apply ev_bytesLit)
    | (apply evs_nil)
    | (apply evs_cons <;> ev)
    | (apply pk_nil)
    | (apply pk_cons <;> ev)
    | (apply ev_packed; ev)
    | (apply pack_bytes)
    | (apply pack_be)
    | (apply ev_kec; ev)
    | (apply ev_len; lks)
    | (apply ev_slice <;> ev)
    | (apply ev_add <;> ev)
    | (apply ev_sub <;> ev)
    | (apply ev_mul <;> ev)
    | (apply ev_div <;> ev)
    | (apply ev_mod <;> ev)
    | (apply ev_exp <;> ev)
    | (apply ev_lt <;> ev)
    | (apply ev_eq <;> ev)
    | (apply ev_ne <;> ev)
    | (apply ev_eqB <;> ev)
    | (apply ev_iteB <;> ev)
    | (apply ev_or <;> ev)
    | (apply ev_boolLit)
    | (apply pack_raw)
    | (apply pack_fb; (simp only [List.length_take]; omega))
    | (apply ev_cast'; ev; first
        | exact cast_u256_fb _ (by assumption) _ _
        | exact cast_fb32 _ (by assumption) _ (by decide) _
        | exact cast_fb_bytes _ _ (by simp only [List.length_take]; omega))
    | omega
    | positivity)

theorem run_ite_true' {st : Frame} {evm : EVM.State} {c : Expr} {thenB elseB rest : List Stmt} {v : Value}
    {b : Bool} (hc : evalExpr? cfg st evm c = .ok (.bool b)) (hb : b = true) (h : Runs fork st evm thenB v) :
    Runs fork st evm (.ite c thenB elseB :: rest) v := run_ite_true (hb ▸ hc) h

theorem run_ite_false' {st : Frame} {evm : EVM.State} {c : Expr} {thenB rest : List Stmt} {v : Value}
    {b : Bool} (hc : evalExpr? cfg st evm c = .ok (.bool b)) (hb : b = false) (h : Runs fork st evm rest v) :
    Runs fork st evm (.ite c thenB [] :: rest) v := run_ite_false (hb ▸ hc) h

/-- One iteration of a loop: the body, then the post statement, then the invariant. -/
theorem step_intro {imms : Stele.Store} {evm : EVM.State} {L L1 L' : Stele.Store} {body post : List Stmt}
    {Q : Stele.Store → Prop}
    (h1 : ExecBlock fork cfg { contract := C, locals := L, immutables := imms } evm body
      (.ok { contract := C, locals := L1, immutables := imms } evm))
    (h2 : ExecBlock fork cfg { contract := C, locals := L1, immutables := imms } evm post
      (.ok { contract := C, locals := L', immutables := imms } evm))
    (h3 : Q L') :
    ∃ L1, ExecBlock fork cfg { contract := C, locals := L, immutables := imms } evm body
            (.ok { contract := C, locals := L1, immutables := imms } evm) ∧
          ∃ L', ExecBlock fork cfg { contract := C, locals := L1, immutables := imms } evm post
            (.ok { contract := C, locals := L', immutables := imms } evm) ∧ Q L' :=
  ⟨L1, h1, L', h2, h3⟩

theorem run_ret' {st : Frame} {evm : EVM.State} {e : Expr} {v w : Value} {rest : List Stmt}
    (he : evalExpr? cfg st evm e = .ok v) (h : v = w) : Runs fork st evm (.return [e] :: rest) w :=
  h ▸ run_ret he

/-- Statements: an internal call to a function whose `Returns` lemma is given, a `let`, an assignment. -/
macro "scall " t:term : tactic => `(tactic| (apply run_call; rfl; ev; exact $t))
macro "slet" : tactic => `(tactic| (apply run_let; ev))
macro "sassign" : tactic => `(tactic| (apply run_assign; lk; ev))
macro "bcall " t:term : tactic => `(tactic| (apply blk_call; rfl; ev; exact $t))
macro "blet" : tactic => `(tactic| (apply blk_let; ev))
macro "bassign" : tactic => `(tactic| (apply blk_assign; lk; ev))

end LeanSphincs.SteleProof
