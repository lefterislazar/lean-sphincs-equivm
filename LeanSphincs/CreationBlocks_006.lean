import Reasoning.Reach
import Reasoning.Initcode
import LeanSphincs.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanSphincs.leanSphincsCreationBytecode

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7602`. -/
def leanSphincsCreation_block_7602_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 56)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 284)).toNat 32)) :: (UInt256.ofNat 7634) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7602`. -/
def leanSphincsCreation_block_7602_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 398).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7602. -/
theorem leanSphincsCreation_block_7602 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7602) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7602_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7602_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7602) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 398) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7634) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 284) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_7602_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7602) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7602_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7602_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7602 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7660`. -/
def leanSphincsCreation_block_7660_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 60)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 304)).toNat 32)) :: (UInt256.ofNat 7692) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7660`. -/
def leanSphincsCreation_block_7660_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6784692728748995825599862402852807100777538164002376799186967812963659939840).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 418).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7660. -/
theorem leanSphincsCreation_block_7660 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7660) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7660_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7660_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7660) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 418) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 6784692728748995825599862402852807100777538164002376799186967812963659939840) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7692) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 304) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_7660_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7660) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7660_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7660_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7660 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7718`. -/
def leanSphincsCreation_block_7718_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 64)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 324)).toNat 32)) :: (UInt256.ofNat 7750) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7718`. -/
def leanSphincsCreation_block_7718_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7237005577332262213973186563042994240829374041602535252466099000494570602496).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 438).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7718. -/
theorem leanSphincsCreation_block_7718 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7718) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7718_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7718_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7718) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 438) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 7237005577332262213973186563042994240829374041602535252466099000494570602496) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7750) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 324) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_7718_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7718) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7718_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7718_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7718 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7776`. -/
def leanSphincsCreation_block_7776_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 68)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 344)).toNat 32)) :: (UInt256.ofNat 7808) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7776`. -/
def leanSphincsCreation_block_7776_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7689318425915528602346510723233181380881209919202693705745230188025481265152).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 458).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7776. -/
theorem leanSphincsCreation_block_7776 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7776) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7776_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7776_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7776) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 458) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 7689318425915528602346510723233181380881209919202693705745230188025481265152) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7808) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 344) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_7776_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7776) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7776_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7776_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7776 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7834`. -/
def leanSphincsCreation_block_7834_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 72)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 364)).toNat 32)) :: (UInt256.ofNat 7866) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7834`. -/
def leanSphincsCreation_block_7834_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8141631274498794990719834883423368520933045796802852159024361375556391927808).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 478).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7834. -/
theorem leanSphincsCreation_block_7834 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7834) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7834_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7834_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7834) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 478) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 8141631274498794990719834883423368520933045796802852159024361375556391927808) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7866) d6.head (by evm_ov)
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
  have r13 := r12.push1 (UInt256.ofNat 72) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_7834_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7834) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7834_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7834_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7834 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7892`. -/
def leanSphincsCreation_block_7892_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 76)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 384)).toNat 32)) :: (UInt256.ofNat 7924) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7892`. -/
def leanSphincsCreation_block_7892_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8593944123082061379093159043613555660984881674403010612303492563087302590464).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 498).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7892. -/
theorem leanSphincsCreation_block_7892 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7892) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7892_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7892_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 498) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 498) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 498) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7892) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 498) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 8593944123082061379093159043613555660984881674403010612303492563087302590464) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7924) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 384) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_7892_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7892) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7892_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7892_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7892 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_7950`. -/
def leanSphincsCreation_block_7950_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 80)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 404)).toNat 32)) :: (UInt256.ofNat 7982) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_7950`. -/
def leanSphincsCreation_block_7950_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9046256971665327767466483203803742801036717552003169065582623750618213253120).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 518).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7950. -/
theorem leanSphincsCreation_block_7950 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7950) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7950_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7950_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 518) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 518) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 518) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 7950) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 518) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 9046256971665327767466483203803742801036717552003169065582623750618213253120) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7982) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 404) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_7950_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 7950) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_7950_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_7950_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_7950 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8008`. -/
def leanSphincsCreation_block_8008_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 84)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 424)).toNat 32)) :: (UInt256.ofNat 8040) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8008`. -/
def leanSphincsCreation_block_8008_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9498569820248594155839807363993929941088553429603327518861754938149123915776).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 538).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8008. -/
theorem leanSphincsCreation_block_8008 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8008) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8008_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8008_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 538) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 538) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 538) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8008) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 538) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 9498569820248594155839807363993929941088553429603327518861754938149123915776) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8040) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 424) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8008_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8008) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8008_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8008_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8008 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8066`. -/
def leanSphincsCreation_block_8066_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 88)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 444)).toNat 32)) :: (UInt256.ofNat 8098) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8066`. -/
def leanSphincsCreation_block_8066_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9950882668831860544213131524184117081140389307203485972140886125680034578432).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 558).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8066. -/
theorem leanSphincsCreation_block_8066 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8066) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8066_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8066_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 558) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 558) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 558) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8066) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 558) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 9950882668831860544213131524184117081140389307203485972140886125680034578432) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8098) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 444) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8066_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8066) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8066_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8066_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8066 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8124`. -/
def leanSphincsCreation_block_8124_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 92)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 464)).toNat 32)) :: (UInt256.ofNat 8156) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8124`. -/
def leanSphincsCreation_block_8124_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 10403195517415126932586455684374304221192225184803644425420017313210945241088).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 578).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8124. -/
theorem leanSphincsCreation_block_8124 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8124) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8124_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8124_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 578) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 578) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 578) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8124) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 578) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 10403195517415126932586455684374304221192225184803644425420017313210945241088) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8156) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 464) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8124_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8124) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8124_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8124_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8124 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8182`. -/
def leanSphincsCreation_block_8182_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 96)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 484)).toNat 32)) :: (UInt256.ofNat 8214) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8182`. -/
def leanSphincsCreation_block_8182_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 10855508365998393320959779844564491361244061062403802878699148500741855903744).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 598).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8182. -/
theorem leanSphincsCreation_block_8182 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8182) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8182_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8182_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 598) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 598) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 598) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8182) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 598) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 10855508365998393320959779844564491361244061062403802878699148500741855903744) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8214) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 484) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8182_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8182) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8182_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8182_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8182 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8240`. -/
def leanSphincsCreation_block_8240_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 100)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 504)).toNat 32)) :: (UInt256.ofNat 8272) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8240`. -/
def leanSphincsCreation_block_8240_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 11307821214581659709333104004754678501295896940003961331978279688272766566400).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 618).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8240. -/
theorem leanSphincsCreation_block_8240 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8240) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8240_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8240_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 618) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 618) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 618) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8240) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 618) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 11307821214581659709333104004754678501295896940003961331978279688272766566400) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8272) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 504) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8240_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8240) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8240_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8240_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8240 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8298`. -/
def leanSphincsCreation_block_8298_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 104)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 524)).toNat 32)) :: (UInt256.ofNat 8330) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8298`. -/
def leanSphincsCreation_block_8298_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 11760134063164926097706428164944865641347732817604119785257410875803677229056).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 638).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8298. -/
theorem leanSphincsCreation_block_8298 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8298) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8298_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8298_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 638) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 638) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 638) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8298) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 638) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 11760134063164926097706428164944865641347732817604119785257410875803677229056) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8330) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 524) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8298_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8298) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8298_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8298_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8298 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8356`. -/
def leanSphincsCreation_block_8356_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 108)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 544)).toNat 32)) :: (UInt256.ofNat 8388) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8356`. -/
def leanSphincsCreation_block_8356_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 12212446911748192486079752325135052781399568695204278238536542063334587891712).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 658).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8356. -/
theorem leanSphincsCreation_block_8356 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8356) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8356_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8356_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8356) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 658) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 12212446911748192486079752325135052781399568695204278238536542063334587891712) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8388) d6.head (by evm_ov)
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
  have r13 := r12.push1 (UInt256.ofNat 108) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8356_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8356) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8356_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8356_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8356 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8414`. -/
def leanSphincsCreation_block_8414_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 112)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 564)).toNat 32)) :: (UInt256.ofNat 8446) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8414`. -/
def leanSphincsCreation_block_8414_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 12664759760331458874453076485325239921451404572804436691815673250865498554368).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 678).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8414. -/
theorem leanSphincsCreation_block_8414 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8414) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8414_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8414_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 678) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 678) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 678) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8414) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 678) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 12664759760331458874453076485325239921451404572804436691815673250865498554368) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8446) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 564) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8414_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8414) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8414_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8414_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8414 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8472`. -/
def leanSphincsCreation_block_8472_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 116)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 584)).toNat 32)) :: (UInt256.ofNat 8504) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8472`. -/
def leanSphincsCreation_block_8472_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 13117072608914725262826400645515427061503240450404595145094804438396409217024).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 698).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8472. -/
theorem leanSphincsCreation_block_8472 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8472) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8472_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8472_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 698) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 698) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 698) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8472) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 698) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 13117072608914725262826400645515427061503240450404595145094804438396409217024) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8504) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 584) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8472_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8472) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8472_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8472_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8472 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8530`. -/
def leanSphincsCreation_block_8530_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 120)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 604)).toNat 32)) :: (UInt256.ofNat 8562) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8530`. -/
def leanSphincsCreation_block_8530_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 13569385457497991651199724805705614201555076328004753598373935625927319879680).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 718).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8530. -/
theorem leanSphincsCreation_block_8530 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8530) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8530_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8530_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 718) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 718) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 718) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8530) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 718) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 13569385457497991651199724805705614201555076328004753598373935625927319879680) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8562) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 604) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8530_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8530) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8530_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8530_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8530 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8588`. -/
def leanSphincsCreation_block_8588_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 124)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 624)).toNat 32)) :: (UInt256.ofNat 8620) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8588`. -/
def leanSphincsCreation_block_8588_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14021698306081258039573048965895801341606912205604912051653066813458230542336).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 738).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8588. -/
theorem leanSphincsCreation_block_8588 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8588) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8588_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8588_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 738) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 738) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 738) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8588) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 738) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 14021698306081258039573048965895801341606912205604912051653066813458230542336) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8620) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 624) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8588_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8588) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8588_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8588_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8588 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8646`. -/
def leanSphincsCreation_block_8646_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 128)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 644)).toNat 32)) :: (UInt256.ofNat 8678) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8646`. -/
def leanSphincsCreation_block_8646_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14474011154664524427946373126085988481658748083205070504932198000989141204992).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 758).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8646. -/
theorem leanSphincsCreation_block_8646 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8646) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8646_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8646_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 758) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 758) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 758) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8646) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 758) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 14474011154664524427946373126085988481658748083205070504932198000989141204992) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8678) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 644) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8646_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8646) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8646_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8646_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8646 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8704`. -/
def leanSphincsCreation_block_8704_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 132)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 664)).toNat 32)) :: (UInt256.ofNat 8736) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8704`. -/
def leanSphincsCreation_block_8704_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14926324003247790816319697286276175621710583960805228958211329188520051867648).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 778).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8704. -/
theorem leanSphincsCreation_block_8704 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8704) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8704_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8704_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 778) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 778) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 778) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8704) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 778) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 14926324003247790816319697286276175621710583960805228958211329188520051867648) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8736) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 664) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8704_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8704) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8704_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8704_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8704 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

end leanSphincsCreationBlocks
