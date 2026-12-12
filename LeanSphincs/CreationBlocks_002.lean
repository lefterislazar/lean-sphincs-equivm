import Reasoning.Reach
import Reasoning.Initcode
import LeanSphincs.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanSphincs.leanSphincsCreationBytecode

/-- Final stack for bytecode block summary `leanSphincsCreation_block_150_fallthrough`. -/
def leanSphincsCreation_block_150_fallthrough_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x0 :: x1 :: x2 :: x3 :: (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 150. -/
theorem leanSphincsCreation_block_150_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) (UInt256.ofNat 18446744073709551615)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 150) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (leanSphincsCreation_block_150_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 10) (C + ((37))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 61) rfl).drop 34 150 rfl
  have r1 := r0.dup5 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 4) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 8) rfl
  have r7 := r6.dup7 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 165) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_150_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) (UInt256.ofNat 18446744073709551615)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 150) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (leanSphincsCreation_block_150_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_150_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 171. -/
theorem leanSphincsCreation_block_171_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 165) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 61) rfl).drop 44 171 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 36) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup8 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 165) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (j tail (UInt256.ofNat 165) hvalid) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_171_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 165) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_171_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 171. -/
theorem leanSphincsCreation_block_171_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 61) rfl).drop 44 171 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 36) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup8 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 165) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_171_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_171_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_183`. -/
def leanSphincsCreation_block_183_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x1 :: x2 :: x3 :: ((UInt256.ofNat 36) + x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 183. -/
theorem leanSphincsCreation_block_183 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 10713) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10713) (leanSphincsCreation_block_183_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 5) (C + ((20))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 61) rfl).drop 53 183 rfl
  have r1 := r0.push1 (UInt256.ofNat 36) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 10713) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (j tail (UInt256.ofNat 10713) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_183_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 10713) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10713) (leanSphincsCreation_block_183_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_183 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 191. -/
theorem leanSphincsCreation_block_191 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 191) R mem aw rdata σ k C)
    : RDrev fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 191) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `leanSphincsCreation_block_195`. -/
def leanSphincsCreation_block_195_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x0 (UInt256.ofNat 2)) :: (UInt256.ofNat 1) :: (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) :: (UInt256.ofNat 20) :: x2 :: (UInt256.ofNat 20) :: x0 :: x1 :: (UInt256.ofNat 42949672960) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_195`. -/
def leanSphincsCreation_block_195_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (ee.calldata.write (x2 + (UInt256.ofNat 40)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x1 (UInt256.shiftRight x0 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 20)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) ((UInt256.lor x1 x0).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor x1 x0).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x1 (UInt256.shiftRight x0 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 20)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) ((UInt256.lor x1 x0).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor x1 x0).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat)

/-- Automatically generated RD summary for bytecode block at pc 195. -/
theorem leanSphincsCreation_block_195 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 195) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 378) (leanSphincsCreation_block_195_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincsCreation_block_195_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) rdata σ (k + 64) (C + ((176) + (memExpansionCost aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) + (30 + 6 * (((UInt256.ofNat 62).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) + (3 + 3 * (((UInt256.ofNat 20).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) + (3 + 3 * (((UInt256.ofNat 20).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 195) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 20) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.pushConst (UInt256.ofNat 42949672960) (width := 5) (op := .PUSH5) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 5) rfl
  have r4 := r3.swap4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.calldataload d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 42) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup5 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 10) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 32) rfl
  have r16 := r15.push1 (UInt256.ofNat 1) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.and d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.byte d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 62) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push0 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genKeccak256 r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup2 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup2 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup4 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 104) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.sub d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genCalldatacopy r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d32.head (by evm_ov)
  have d33 := d32.next (Nat.succ 32) rfl
  have r34 := r33.push1 (UInt256.ofNat 1) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.dup6 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup2 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.shr d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.pushConst (UInt256.ofNat 4294967296) (width := 5) (op := .PUSH5) (by decide) d37.head (by evm_ov)
  have d38 := d37.next (Nat.succ 5) rfl
  have r39 := r38.dup2 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.dup10 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.or d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.or d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push1 (UInt256.ofNat 10) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := RD.genMstore r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.and d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.byte d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (UInt256.ofNat 82) d46.head (by evm_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.push0 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := RD.genKeccak256 r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.dup2 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := RD.genMstore r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 40) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := r52.dup4 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.add d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.swap1 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (UInt256.ofNat 104) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.sub d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := RD.genCalldatacopy r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup2 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d59.head (by evm_ov)
  have d60 := d59.next (Nat.succ 32) rfl
  have r61 := r60.push1 (UInt256.ofNat 1) d60.head (by evm_ov)
  have d61 := d60.next 2 rfl
  have r62 := r61.dup6 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push1 (UInt256.ofNat 2) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.shr d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_195_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 195) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 378) (leanSphincsCreation_block_195_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincsCreation_block_195_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_195 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_378`. -/
def leanSphincsCreation_block_378_stack {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 82) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) :: x5 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_378`. -/
def leanSphincsCreation_block_378_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 80)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 60)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x7 x0) (UInt256.ofNat 8589934592)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 x0) (UInt256.ofNat 8589934592)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x0 x1) x2).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)).toNat x3.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 60)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x7 x0) (UInt256.ofNat 8589934592)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 x0) (UInt256.ofNat 8589934592)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x0 x1) x2).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)).toNat x3.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x5.toNat) (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 378. -/
theorem leanSphincsCreation_block_378 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 378) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 535) (leanSphincsCreation_block_378_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_378_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x5) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((178) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)) x3) + (3 + 3 * ((x3.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x5) + (3 + 3 * ((x5.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x0 x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x0 x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x5) (UInt256.ofNat 10) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 195) rfl).drop 64 378 rfl
  have r1 := r0.pushConst (UInt256.ofNat 8589934592) (width := 5) (op := .PUSH5) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 5) rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup10 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.or d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 10) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.byte d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 82) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genKeccak256 r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 60) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup4 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 104) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.sub d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genCalldatacopy r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d22.head (by evm_ov)
  have d23 := d22.next (Nat.succ 32) rfl
  have r24 := r23.push1 (UInt256.ofNat 1) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup6 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 3) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.shr d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.pushConst (UInt256.ofNat 12884901888) (width := 5) (op := .PUSH5) (by decide) d27.head (by evm_ov)
  have d28 := d27.next (Nat.succ 5) rfl
  have r29 := r28.dup2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup10 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.or d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.or d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 10) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := RD.genMstore r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.and d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.byte d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 82) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.push0 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genKeccak256 r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.dup2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := RD.genMstore r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 80) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.dup4 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.add d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push1 (UInt256.ofNat 104) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := r46.sub d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genCalldatacopy r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d49.head (by evm_ov)
  have d50 := d49.next (Nat.succ 32) rfl
  have r51 := r50.push1 (UInt256.ofNat 1) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.dup6 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push1 (UInt256.ofNat 4) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.shr d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.pushConst (UInt256.ofNat 17179869184) (width := 5) (op := .PUSH5) (by decide) d54.head (by evm_ov)
  have d55 := d54.next (Nat.succ 5) rfl
  have r56 := r55.dup2 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup10 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.or d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.or d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push1 (UInt256.ofNat 10) d59.head (by evm_ov)
  have d60 := d59.next 2 rfl
  have r61 := RD.genMstore r60 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.and d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.byte d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push1 (UInt256.ofNat 82) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_378_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 378) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 535) (leanSphincsCreation_block_378_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_378_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_378 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_535`. -/
def leanSphincsCreation_block_535_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) :: (x3 + (UInt256.ofNat 140)) :: x4 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_535`. -/
def leanSphincsCreation_block_535_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 6))) (UInt256.ofNat 25769803776)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 120)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 100)).toNat ((keccakWord (⟨0⟩ : UInt256) x0 mem).toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 100)).toNat ((keccakWord (⟨0⟩ : UInt256) x0 mem).toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 6))) (UInt256.ofNat 25769803776)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 120)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 100)).toNat ((keccakWord (⟨0⟩ : UInt256) x0 mem).toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 100)).toNat ((keccakWord (⟨0⟩ : UInt256) x0 mem).toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 535. -/
theorem leanSphincsCreation_block_535 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 535) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (leanSphincsCreation_block_535_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_535_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((174) + (memExpansionCost aw (⟨0⟩ : UInt256) x0) + (30 + 6 * ((x0.toNat + 31) / 32)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) x0) x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 195) rfl).drop 128 535 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genKeccak256 r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 100) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 104) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.sub d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genCalldatacopy r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 32) rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup6 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 5) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.shr d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 21474836480) (width := 5) (op := .PUSH5) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 5) rfl
  have r19 := r18.dup2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup10 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.or d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.or d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 10) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.byte d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 82) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.push0 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genKeccak256 r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genMstore r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 120) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup4 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.swap1 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (UInt256.ofNat 104) d35.head (by evm_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.sub d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genCalldatacopy r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d39.head (by evm_ov)
  have d40 := d39.next (Nat.succ 32) rfl
  have r41 := r40.push1 (UInt256.ofNat 1) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.dup6 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push1 (UInt256.ofNat 6) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := r43.shr d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.pushConst (UInt256.ofNat 25769803776) (width := 5) (op := .PUSH5) (by decide) d44.head (by evm_ov)
  have d45 := d44.next (Nat.succ 5) rfl
  have r46 := r45.dup2 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup10 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.or d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.or d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 10) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := RD.genMstore r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.and d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.byte d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push1 (UInt256.ofNat 82) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.push0 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := RD.genKeccak256 r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup2 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := RD.genMstore r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 140) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  have r60 := r59.dup4 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.add d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap1 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push1 (UInt256.ofNat 104) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.sub d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_535_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 535) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (leanSphincsCreation_block_535_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_535_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_535 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_687`. -/
def leanSphincsCreation_block_687_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (x6 :: (UInt256.shiftRight x5 (UInt256.ofNat 9)) :: (UInt256.ofNat 38654705664) :: (UInt256.shiftRight x5 (UInt256.ofNat 9)) :: (UInt256.ofNat 1) :: (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) :: (UInt256.ofNat 200) :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_687`. -/
def leanSphincsCreation_block_687_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 180)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 160)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 7))) (UInt256.ofNat 30064771072)).toByteArray.write 0 (ee.calldata.write x1.toNat mem x0.toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 7))) (UInt256.ofNat 30064771072)).toByteArray.write 0 (ee.calldata.write x1.toNat mem x0.toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 160)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 7))) (UInt256.ofNat 30064771072)).toByteArray.write 0 (ee.calldata.write x1.toNat mem x0.toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 7))) (UInt256.ofNat 30064771072)).toByteArray.write 0 (ee.calldata.write x1.toNat mem x0.toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 687. -/
theorem leanSphincsCreation_block_687 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 877) (leanSphincsCreation_block_687_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_687_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw x0 x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x0 x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 7)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 195) rfl).drop 192 687 rfl
  have r1 := RD.genCalldatacopy r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 7) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 30064771072) (width := 5) (op := .PUSH5) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 5) rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup10 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.or d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 10) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.byte d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 82) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push0 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genKeccak256 r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMstore r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 160) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 104) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.sub d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genCalldatacopy r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d29.head (by evm_ov)
  have d30 := d29.next (Nat.succ 32) rfl
  have r31 := r30.push1 (UInt256.ofNat 1) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.dup6 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 8) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.shr d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.pushConst (UInt256.ofNat 34359738368) (width := 5) (op := .PUSH5) (by decide) d34.head (by evm_ov)
  have d35 := d34.next (Nat.succ 5) rfl
  have r36 := r35.dup2 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup10 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.or d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.or d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push1 (UInt256.ofNat 10) d39.head (by evm_ov)
  have d40 := d39.next 2 rfl
  have r41 := RD.genMstore r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.and d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.byte d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 82) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.push0 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genKeccak256 r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genMstore r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 180) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.dup4 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.add d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap1 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push1 (UInt256.ofNat 104) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.sub d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := RD.genCalldatacopy r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (UInt256.ofNat 200) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d56.head (by evm_ov)
  have d57 := d56.next (Nat.succ 32) rfl
  have r58 := r57.push1 (UInt256.ofNat 1) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := r58.dup6 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push1 (UInt256.ofNat 9) d59.head (by evm_ov)
  have d60 := d59.next 2 rfl
  have r61 := r60.shr d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.pushConst (UInt256.ofNat 38654705664) (width := 5) (op := .PUSH5) (by decide) d61.head (by evm_ov)
  have d62 := d61.next (Nat.succ 5) rfl
  have r63 := r62.dup2 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup10 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_687_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 877) (leanSphincsCreation_block_687_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_687_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_687 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_877`. -/
def leanSphincsCreation_block_877_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor (UInt256.shiftRight x9 (UInt256.ofNat 10)) x10) x11).toByteArray.write 0 (ee.calldata.write (x7 + x6).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x3 x4) x5).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x3 x4) x5)).toNat x8.toNat) (UInt256.ofNat 10).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_877`. -/
def leanSphincsCreation_block_877_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor (UInt256.shiftRight x9 (UInt256.ofNat 10)) x10) x11).toByteArray.write 0 (ee.calldata.write (x7 + x6).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x3 x4) x5).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x3 x4) x5)).toNat x8.toNat) (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 877. -/
theorem leanSphincsCreation_block_877 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x12 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 877) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x12 (leanSphincsCreation_block_877_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) (leanSphincsCreation_block_877_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11)) (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x3 x4) x5) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x3 x4) x5)) x8) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) rdata σ (k + 28) (C + ((78) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x3 x4) x5) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x3 x4) x5) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x3 x4) x5)) x8) + (3 + 3 * ((x8.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x3 x4) x5) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x3 x4) x5)) x8) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x3 x4) x5) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x3 x4) x5)) x8) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 195) rfl).drop 256 877 rfl
  have r1 := r0.or d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.or d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 10) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.byte d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 82) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genKeccak256 r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 104) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.sub d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genCalldatacopy r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 10) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shr d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.or d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 10) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 82) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.push0 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genKeccak256 r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.jump d27.head (j tail x12 hvalid) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_877_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x12 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 877) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x12 (leanSphincsCreation_block_877_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) (leanSphincsCreation_block_877_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_877 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 911. -/
theorem leanSphincsCreation_block_911_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 79607061350654884353705052193472936649123114457627887777127089005440276627456)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1524) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 911) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1524) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 911) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 79607061350654884353705052193472936649123114457627887777127089005440276627456) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1524) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 1524) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_911_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 79607061350654884353705052193472936649123114457627887777127089005440276627456)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1524) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 911) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1524) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_911_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 911. -/
theorem leanSphincsCreation_block_911_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 79607061350654884353705052193472936649123114457627887777127089005440276627456)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 911) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 951) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 911) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 79607061350654884353705052193472936649123114457627887777127089005440276627456) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1524) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_911_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 79607061350654884353705052193472936649123114457627887777127089005440276627456)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 911) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 951) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_911_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 951. -/
theorem leanSphincsCreation_block_951_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 101318078082651670995624611882601919371611236582435493534525386006923988434944)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1050) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 951) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1050) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 911) rfl).drop 6 951 rfl
  have r1 := r0.pushConst (UInt256.ofNat 101318078082651670995624611882601919371611236582435493534525386006923988434944) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1050) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 1050) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_951_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 101318078082651670995624611882601919371611236582435493534525386006923988434944)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1050) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 951) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1050) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_951_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 951. -/
theorem leanSphincsCreation_block_951_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 101318078082651670995624611882601919371611236582435493534525386006923988434944)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 951) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 990) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 911) rfl).drop 6 951 rfl
  have r1 := r0.pushConst (UInt256.ofNat 101318078082651670995624611882601919371611236582435493534525386006923988434944) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1050) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_951_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 101318078082651670995624611882601919371611236582435493534525386006923988434944)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 951) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 990) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_951_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_990_taken`. -/
def leanSphincsCreation_block_990_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 990. -/
theorem leanSphincsCreation_block_990_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 108555083659983933209597798445644913612440610624038028786991485007418559037440) x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1004) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 990) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1004) (leanSphincsCreation_block_990_taken_stack (R := R)) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 911) rfl).drop 11 990 rfl
  have r1 := r0.pushConst (UInt256.ofNat 108555083659983933209597798445644913612440610624038028786991485007418559037440) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.gt d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1004) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (j tail (UInt256.ofNat 1004) hvalid) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_990_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 108555083659983933209597798445644913612440610624038028786991485007418559037440) x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1004) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 990) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1004) (leanSphincsCreation_block_990_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_990_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_990_fallthrough`. -/
def leanSphincsCreation_block_990_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 990. -/
theorem leanSphincsCreation_block_990_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 108555083659983933209597798445644913612440610624038028786991485007418559037440) x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 990) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1028) (leanSphincsCreation_block_990_fallthrough_stack (R := R)) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 911) rfl).drop 11 990 rfl
  have r1 := r0.pushConst (UInt256.ofNat 108555083659983933209597798445644913612440610624038028786991485007418559037440) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.gt d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1004) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_990_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 108555083659983933209597798445644913612440610624038028786991485007418559037440) x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 990) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1028) (leanSphincsCreation_block_990_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_990_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_1028`. -/
def leanSphincsCreation_block_1028_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1028. -/
theorem leanSphincsCreation_block_1028 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1028) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_1028_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 2) (C + ((11))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 911) rfl).drop 15 1028 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.jump d1.head (j tail x1 hvalid) (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_1028_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1028) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_1028_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_1028 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_1030`. -/
def leanSphincsCreation_block_1030_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (x0.toByteArray.write 0 ((UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184).toByteArray.write 0 mem (UInt256.ofNat 41).toNat 32) (UInt256.ofNat 42).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_1030`. -/
def leanSphincsCreation_block_1030_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 ((UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184).toByteArray.write 0 mem (UInt256.ofNat 41).toNat 32) (UInt256.ofNat 42).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1030. -/
theorem leanSphincsCreation_block_1030 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_1030_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincsCreation_block_1030_memory (mem := mem) (x0 := x0)) (M (M (M aw (UInt256.ofNat 41) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) rdata σ (k + 11) (C + ((32) + (memExpansionCost aw (UInt256.ofNat 41) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 41) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 41) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) + (30 + 6 * (((UInt256.ofNat 62).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 1030) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.push1 (UInt256.ofNat 41) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 42) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 62) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head (j tail x1 hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_1030_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_1030_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincsCreation_block_1030_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_1030 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1076. -/
theorem leanSphincsCreation_block_1076_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 94081072505319408781651425319558925130781862540832958282059287006429417832448)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1179) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1076) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1179) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 1076) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 94081072505319408781651425319558925130781862540832958282059287006429417832448) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1179) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 1179) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_1076_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 94081072505319408781651425319558925130781862540832958282059287006429417832448)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 1179) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1076) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1179) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_1076_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1076. -/
theorem leanSphincsCreation_block_1076_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 94081072505319408781651425319558925130781862540832958282059287006429417832448)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1076) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1116) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 1076) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 94081072505319408781651425319558925130781862540832958282059287006429417832448) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1179) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_1076_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.lt x0 (UInt256.ofNat 94081072505319408781651425319558925130781862540832958282059287006429417832448)) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1076) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1116) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_1076_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end leanSphincsCreationBlocks
