import Reasoning.Reach
import Reasoning.Initcode
import LeanSphincs.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanSphincs.leanSphincsCreationBytecode

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7592`. -/
def leanSphincsCreation_block_7592_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 56)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 256)).toNat 32)) :: (UInt256.ofNat 7624) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7592`. -/
def leanSphincsCreation_block_7592_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 370).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7592. -/
theorem leanSphincsCreation_block_7592 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7592) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7592_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7592_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 370) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 370) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 370) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7592) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 370) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7624) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 256) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 56) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7592_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7592) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7592_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7592_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7592 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7650`. -/
def leanSphincsCreation_block_7650_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 60)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 274)).toNat 32)) :: (UInt256.ofNat 7682) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7650`. -/
def leanSphincsCreation_block_7650_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6784692728748995825599862402852807100777538164002376799186967812963659939840).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 388).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7650. -/
theorem leanSphincsCreation_block_7650 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7650) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7650_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7650_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 388) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 388) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 388) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7650) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 388) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 6784692728748995825599862402852807100777538164002376799186967812963659939840) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7682) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 274) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 60) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7650_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7650) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7650_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7650_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7650 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7708`. -/
def leanSphincsCreation_block_7708_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 64)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 292)).toNat 32)) :: (UInt256.ofNat 7740) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7708`. -/
def leanSphincsCreation_block_7708_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7237005577332262213973186563042994240829374041602535252466099000494570602496).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 406).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7708. -/
theorem leanSphincsCreation_block_7708 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7708) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7708_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7708_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 406) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 406) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 406) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7708) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 406) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 7237005577332262213973186563042994240829374041602535252466099000494570602496) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7740) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 292) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 64) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7708_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7708) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7708_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7708_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7708 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7766`. -/
def leanSphincsCreation_block_7766_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 68)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 310)).toNat 32)) :: (UInt256.ofNat 7798) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7766`. -/
def leanSphincsCreation_block_7766_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7689318425915528602346510723233181380881209919202693705745230188025481265152).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 424).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7766. -/
theorem leanSphincsCreation_block_7766 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7766) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7766_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7766_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 424) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 424) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 424) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7766) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 424) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 7689318425915528602346510723233181380881209919202693705745230188025481265152) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7798) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 310) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 68) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7766_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7766) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7766_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7766_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7766 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7824`. -/
def leanSphincsCreation_block_7824_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 72)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 328)).toNat 32)) :: (UInt256.ofNat 7856) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7824`. -/
def leanSphincsCreation_block_7824_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8141631274498794990719834883423368520933045796802852159024361375556391927808).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 442).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7824. -/
theorem leanSphincsCreation_block_7824 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7824) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7824_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7824_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 442) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 442) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 442) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7824) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 442) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 8141631274498794990719834883423368520933045796802852159024361375556391927808) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7856) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 328) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 72) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7824_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7824) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7824_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7824_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7824 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7882`. -/
def leanSphincsCreation_block_7882_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 76)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 346)).toNat 32)) :: (UInt256.ofNat 7914) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7882`. -/
def leanSphincsCreation_block_7882_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8593944123082061379093159043613555660984881674403010612303492563087302590464).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 460).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7882. -/
theorem leanSphincsCreation_block_7882 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7882) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7882_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7882_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 460) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 460) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 460) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7882) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 460) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 8593944123082061379093159043613555660984881674403010612303492563087302590464) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7914) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 346) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 76) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7882_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7882) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7882_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7882_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7882 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7940`. -/
def leanSphincsCreation_block_7940_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 80)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 364)).toNat 32)) :: (UInt256.ofNat 7972) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7940`. -/
def leanSphincsCreation_block_7940_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9046256971665327767466483203803742801036717552003169065582623750618213253120).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 478).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7940. -/
theorem leanSphincsCreation_block_7940 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7940) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7940_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7940_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7940) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 478) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 9046256971665327767466483203803742801036717552003169065582623750618213253120) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7972) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 364) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 80) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7940_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7940) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7940_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7940_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7940 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7998`. -/
def leanSphincsCreation_block_7998_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 84)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 382)).toNat 32)) :: (UInt256.ofNat 8030) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7998`. -/
def leanSphincsCreation_block_7998_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9498569820248594155839807363993929941088553429603327518861754938149123915776).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 496).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7998. -/
theorem leanSphincsCreation_block_7998 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7998) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7998_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7998_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 496) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 496) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 496) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7998) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 496) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 9498569820248594155839807363993929941088553429603327518861754938149123915776) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8030) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 382) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 84) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7998_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7998) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7998_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7998_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7998 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8056`. -/
def leanSphincsCreation_block_8056_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 88)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 400)).toNat 32)) :: (UInt256.ofNat 8088) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8056`. -/
def leanSphincsCreation_block_8056_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9950882668831860544213131524184117081140389307203485972140886125680034578432).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 514).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8056. -/
theorem leanSphincsCreation_block_8056 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8056) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8056_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8056_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 514) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 514) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 514) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8056) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 514) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 9950882668831860544213131524184117081140389307203485972140886125680034578432) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8088) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 400) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 88) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8056_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8056) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8056_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8056_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8056 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8114`. -/
def leanSphincsCreation_block_8114_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 92)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 418)).toNat 32)) :: (UInt256.ofNat 8146) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8114`. -/
def leanSphincsCreation_block_8114_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 10403195517415126932586455684374304221192225184803644425420017313210945241088).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 532).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8114. -/
theorem leanSphincsCreation_block_8114 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8114) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8114_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8114_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 532) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 532) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 532) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8114) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 532) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 10403195517415126932586455684374304221192225184803644425420017313210945241088) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8146) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 418) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 92) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8114_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8114) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8114_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8114_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8114 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8172`. -/
def leanSphincsCreation_block_8172_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 96)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 436)).toNat 32)) :: (UInt256.ofNat 8204) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8172`. -/
def leanSphincsCreation_block_8172_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 10855508365998393320959779844564491361244061062403802878699148500741855903744).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 550).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8172. -/
theorem leanSphincsCreation_block_8172 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8172) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8172_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8172_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 550) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 550) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 550) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8172) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 550) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 10855508365998393320959779844564491361244061062403802878699148500741855903744) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8204) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 436) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 96) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8172_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8172) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8172_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8172_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8172 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8230`. -/
def leanSphincsCreation_block_8230_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 100)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 454)).toNat 32)) :: (UInt256.ofNat 8262) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8230`. -/
def leanSphincsCreation_block_8230_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 11307821214581659709333104004754678501295896940003961331978279688272766566400).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 568).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8230. -/
theorem leanSphincsCreation_block_8230 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8230) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8230_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8230_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 568) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 568) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 568) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8230) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 568) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 11307821214581659709333104004754678501295896940003961331978279688272766566400) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8262) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 454) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 100) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8230_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8230) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8230_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8230_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8230 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8288`. -/
def leanSphincsCreation_block_8288_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 104)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 472)).toNat 32)) :: (UInt256.ofNat 8320) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8288`. -/
def leanSphincsCreation_block_8288_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 11760134063164926097706428164944865641347732817604119785257410875803677229056).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 586).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8288. -/
theorem leanSphincsCreation_block_8288 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8288) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8288_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8288_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 586) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 586) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 586) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8288) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 586) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 11760134063164926097706428164944865641347732817604119785257410875803677229056) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8320) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 472) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 104) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8288_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8288) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8288_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8288_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8288 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8346`. -/
def leanSphincsCreation_block_8346_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 108)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 490)).toNat 32)) :: (UInt256.ofNat 8378) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8346`. -/
def leanSphincsCreation_block_8346_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 12212446911748192486079752325135052781399568695204278238536542063334587891712).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 604).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8346. -/
theorem leanSphincsCreation_block_8346 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8346) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8346_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8346_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 604) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 604) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 604) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8346) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 604) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 12212446911748192486079752325135052781399568695204278238536542063334587891712) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8378) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 490) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 108) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8346_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8346) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8346_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8346_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8346 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8404`. -/
def leanSphincsCreation_block_8404_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 112)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 508)).toNat 32)) :: (UInt256.ofNat 8436) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8404`. -/
def leanSphincsCreation_block_8404_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 12664759760331458874453076485325239921451404572804436691815673250865498554368).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 622).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8404. -/
theorem leanSphincsCreation_block_8404 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8404) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8404_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8404_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 622) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 622) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 622) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8404) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 622) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 12664759760331458874453076485325239921451404572804436691815673250865498554368) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8436) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 508) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 112) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8404_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8404) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8404_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8404_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8404 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8462`. -/
def leanSphincsCreation_block_8462_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 116)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 526)).toNat 32)) :: (UInt256.ofNat 8494) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8462`. -/
def leanSphincsCreation_block_8462_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 13117072608914725262826400645515427061503240450404595145094804438396409217024).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 640).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8462. -/
theorem leanSphincsCreation_block_8462 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8462) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8462_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8462_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 640) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8462) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 640) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 13117072608914725262826400645515427061503240450404595145094804438396409217024) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8494) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 526) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 116) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8462_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8462) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8462_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8462_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8462 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8520`. -/
def leanSphincsCreation_block_8520_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 120)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 544)).toNat 32)) :: (UInt256.ofNat 8552) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8520`. -/
def leanSphincsCreation_block_8520_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 13569385457497991651199724805705614201555076328004753598373935625927319879680).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 658).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8520. -/
theorem leanSphincsCreation_block_8520 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8520) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8520_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8520_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8520) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 658) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 13569385457497991651199724805705614201555076328004753598373935625927319879680) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8552) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 544) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 120) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8520_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8520) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8520_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8520_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8520 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8578`. -/
def leanSphincsCreation_block_8578_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 124)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 562)).toNat 32)) :: (UInt256.ofNat 8610) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8578`. -/
def leanSphincsCreation_block_8578_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14021698306081258039573048965895801341606912205604912051653066813458230542336).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 676).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8578. -/
theorem leanSphincsCreation_block_8578 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8578) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8578_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8578_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 676) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 676) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 676) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8578) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 676) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 14021698306081258039573048965895801341606912205604912051653066813458230542336) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8610) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 562) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 124) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8578_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8578) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8578_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8578_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8578 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8636`. -/
def leanSphincsCreation_block_8636_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 128)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 580)).toNat 32)) :: (UInt256.ofNat 8668) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8636`. -/
def leanSphincsCreation_block_8636_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14474011154664524427946373126085988481658748083205070504932198000989141204992).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 694).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8636. -/
theorem leanSphincsCreation_block_8636 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8636) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8636_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8636_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 694) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 694) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 694) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8636) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 694) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 14474011154664524427946373126085988481658748083205070504932198000989141204992) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8668) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 580) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 128) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8636_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8636) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8636_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8636_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8636 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8694`. -/
def leanSphincsCreation_block_8694_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 132)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 598)).toNat 32)) :: (UInt256.ofNat 8726) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8694`. -/
def leanSphincsCreation_block_8694_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14926324003247790816319697286276175621710583960805228958211329188520051867648).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 712).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8694. -/
theorem leanSphincsCreation_block_8694 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8694) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8694_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8694_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 712) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 712) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 712) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8694) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 712) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 14926324003247790816319697286276175621710583960805228958211329188520051867648) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8726) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 598) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 132) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8694_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8694) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8694_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8694_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8694 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

end leanSphincsCreationBlocks
