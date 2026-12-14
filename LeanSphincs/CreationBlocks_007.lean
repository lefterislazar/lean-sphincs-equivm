import Reasoning.Reach
import Reasoning.Initcode
import LeanSphincs.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanSphincs.leanSphincsCreationBytecode

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8762`. -/
def leanSphincsCreation_block_8762_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 136)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 684)).toNat 32)) :: (UInt256.ofNat 8794) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8762`. -/
def leanSphincsCreation_block_8762_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 15378636851831057204693021446466362761762419838405387411490460376050962530304).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 798).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8762. -/
theorem leanSphincsCreation_block_8762 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8762) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8762_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8762_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 798) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 798) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 798) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8762) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 798) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 15378636851831057204693021446466362761762419838405387411490460376050962530304) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8794) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 684) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 136) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8762_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8762) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8762_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8762_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8762 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8820`. -/
def leanSphincsCreation_block_8820_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 140)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 704)).toNat 32)) :: (UInt256.ofNat 8852) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8820`. -/
def leanSphincsCreation_block_8820_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 15830949700414323593066345606656549901814255716005545864769591563581873192960).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 818).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8820. -/
theorem leanSphincsCreation_block_8820 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8820) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8820_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8820_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 818) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 818) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 818) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8820) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 818) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 15830949700414323593066345606656549901814255716005545864769591563581873192960) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8852) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 704) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 140) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8820_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8820) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8820_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8820_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8820 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8878`. -/
def leanSphincsCreation_block_8878_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 144)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 724)).toNat 32)) :: (UInt256.ofNat 8910) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8878`. -/
def leanSphincsCreation_block_8878_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 16283262548997589981439669766846737041866091593605704318048722751112783855616).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 838).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8878. -/
theorem leanSphincsCreation_block_8878 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8878) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8878_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8878_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 838) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 838) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 838) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8878) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 838) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 16283262548997589981439669766846737041866091593605704318048722751112783855616) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8910) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 724) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 144) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8878_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8878) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8878_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8878_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8878 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8936`. -/
def leanSphincsCreation_block_8936_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 148)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 744)).toNat 32)) :: (UInt256.ofNat 8968) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8936`. -/
def leanSphincsCreation_block_8936_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 16735575397580856369812993927036924181917927471205862771327853938643694518272).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 858).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8936. -/
theorem leanSphincsCreation_block_8936 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8936) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8936_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8936_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 858) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 858) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 858) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8936) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 858) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 16735575397580856369812993927036924181917927471205862771327853938643694518272) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8968) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 744) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 148) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8936_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8936) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8936_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8936_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8936 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8994`. -/
def leanSphincsCreation_block_8994_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 152)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 764)).toNat 32)) :: (UInt256.ofNat 9026) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8994`. -/
def leanSphincsCreation_block_8994_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 17187888246164122758186318087227111321969763348806021224606985126174605180928).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 878).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8994. -/
theorem leanSphincsCreation_block_8994 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8994) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8994_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8994_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 878) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 878) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 878) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8994) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 878) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 17187888246164122758186318087227111321969763348806021224606985126174605180928) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 9026) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 764) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 152) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8994_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8994) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8994_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8994_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8994 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9052`. -/
def leanSphincsCreation_block_9052_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 156)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + x2).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9052`. -/
def leanSphincsCreation_block_9052_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 17640201094747389146559642247417298462021599226406179677886116313705515843584).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 898).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9052. -/
theorem leanSphincsCreation_block_9052 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9052) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_9052_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9052_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 898) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (UInt256.ofNat 898) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 898) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 9052) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 898) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 17640201094747389146559642247417298462021599226406179677886116313705515843584) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.calldataload d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 156) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 885) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jump d12.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9052_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9052) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_9052_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9052_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9052 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9103`. -/
def leanSphincsCreation_block_9103_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 96) (UInt256.ofNat 842) (x0.toByteArray.write 0 mem (UInt256.ofNat 918).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9103`. -/
def leanSphincsCreation_block_9103_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 918).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9103. -/
theorem leanSphincsCreation_block_9103 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9103) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_9103_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincsCreation_block_9103_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 918) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 842)) rdata σ (k + 8) (C + ((24) + (memExpansionCost aw (UInt256.ofNat 918) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 918) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 842)) + (30 + 6 * (((UInt256.ofNat 842).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 9103) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 918) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 842) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push1 (UInt256.ofNat 96) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genKeccak256 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head (j tail x1 hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9103_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9103) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_9103_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincsCreation_block_9103_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9103 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 9116. -/
theorem leanSphincsCreation_block_9116 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9116) R mem aw rdata σ k C)
    : RDret fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) g s0 σ (((⟨0⟩ : UInt256).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 9116) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  exact RD.genRet r6 d6.head (by evm_ov)

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9124`. -/
def leanSphincsCreation_block_9124_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 20)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 2)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) :: (UInt256.ofNat 20) :: x2 :: (UInt256.ofNat 20) :: x1 :: x3 :: (UInt256.ofNat 21474836480) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9124`. -/
def leanSphincsCreation_block_9124_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 20)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9124. -/
theorem leanSphincsCreation_block_9124 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9124) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9310) (leanSphincsCreation_block_9124_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9124_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) rdata σ (k + 64) (C + ((176) + (memExpansionCost aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) + (3 + 3 * (((UInt256.ofNat 20).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) + (3 + 3 * (((UInt256.ofNat 20).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 9124) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 20) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.pushConst (UInt256.ofNat 21474836480) (width := 5) (op := .PUSH5) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 5) rfl
  have r5 := r4.swap6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d8.head (by evm_ov)
  have d9 := d8.next (Nat.succ 32) rfl
  have r10 := r9.push1 (UInt256.ofNat 1) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup8 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.byte d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 104) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genCalldatacopy r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d20.head (by evm_ov)
  have d21 := d20.next (Nat.succ 32) rfl
  have r22 := r21.push1 (UInt256.ofNat 1) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.shr d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.pushConst (UInt256.ofNat 4294967296) (width := 5) (op := .PUSH5) (by decide) d25.head (by evm_ov)
  have d26 := d25.next (Nat.succ 5) rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup10 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.or d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.or d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 10) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.and d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.byte d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 82) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.push0 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genKeccak256 r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.dup2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup4 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.add d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 104) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.sub d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genCalldatacopy r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d47.head (by evm_ov)
  have d48 := d47.next (Nat.succ 32) rfl
  have r49 := r48.push1 (UInt256.ofNat 1) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.dup6 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 2) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.shr d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.pushConst (UInt256.ofNat 8589934592) (width := 5) (op := .PUSH5) (by decide) d52.head (by evm_ov)
  have d53 := d52.next (Nat.succ 5) rfl
  have r54 := r53.dup2 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup10 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.or d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.or d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push1 (UInt256.ofNat 10) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := RD.genMstore r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.and d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.byte d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 82) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.push0 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := RD.genKeccak256 r63 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9124_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9124) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9310) (leanSphincsCreation_block_9124_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9124_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9124 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9310`. -/
def leanSphincsCreation_block_9310_stack {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x5 (UInt256.ofNat 5)) :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9310`. -/
def leanSphincsCreation_block_9310_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 80)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 60)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 60)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 9310. -/
theorem leanSphincsCreation_block_9310 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9310) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9463) (leanSphincsCreation_block_9310_stack (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9310_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9124) rfl).drop 64 9310 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 40) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 104) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genCalldatacopy r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d10.head (by evm_ov)
  have d11 := d10.next (Nat.succ 32) rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup6 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 3) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shr d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.pushConst (UInt256.ofNat 12884901888) (width := 5) (op := .PUSH5) (by decide) d15.head (by evm_ov)
  have d16 := d15.next (Nat.succ 5) rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup10 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.or d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 10) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.byte d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 82) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genKeccak256 r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 60) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 104) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.sub d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genCalldatacopy r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 80) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d37.head (by evm_ov)
  have d38 := d37.next (Nat.succ 32) rfl
  have r39 := r38.push1 (UInt256.ofNat 1) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.dup6 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 4) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.shr d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.pushConst (UInt256.ofNat 17179869184) (width := 5) (op := .PUSH5) (by decide) d42.head (by evm_ov)
  have d43 := d42.next (Nat.succ 5) rfl
  have r44 := r43.dup2 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup10 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.or d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.or d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 10) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.and d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.byte d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap2 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push1 (UInt256.ofNat 82) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.push0 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := RD.genKeccak256 r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup4 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := RD.genMstore r56 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.add d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.swap1 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push1 (UInt256.ofNat 104) d59.head (by evm_ov)
  have d60 := d59.next 2 rfl
  have r61 := r60.sub d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := RD.genCalldatacopy r61 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push1 (UInt256.ofNat 5) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.shr d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9310_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9310) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9463) (leanSphincsCreation_block_9310_stack (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9310_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9310 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9463`. -/
def leanSphincsCreation_block_9463_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9463`. -/
def leanSphincsCreation_block_9463_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9463. -/
theorem leanSphincsCreation_block_9463 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x3 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9463) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x3 (leanSphincsCreation_block_9463_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincsCreation_block_9463_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) rdata σ (k + 9) (C + ((28) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9124) rfl).drop 128 9463 rfl
  have r1 := r0.or d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.or d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 10) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 82) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head (j tail x3 hvalid) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9463_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x3 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9463) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x3 (leanSphincsCreation_block_9463_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincsCreation_block_9463_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9463 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9474`. -/
def leanSphincsCreation_block_9474_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 20)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 2)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) :: (UInt256.ofNat 20) :: x2 :: (UInt256.ofNat 20) :: x1 :: x3 :: (UInt256.ofNat 85899345920) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9474`. -/
def leanSphincsCreation_block_9474_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 20)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat (UInt256.ofNat 20).toNat) (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9474. -/
theorem leanSphincsCreation_block_9474 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9474) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9660) (leanSphincsCreation_block_9474_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9474_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) rdata σ (k + 64) (C + ((176) + (memExpansionCost aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) + (3 + 3 * (((UInt256.ofNat 20).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) + (3 + 3 * (((UInt256.ofNat 20).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) (UInt256.ofNat 20)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 20) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.pushConst (UInt256.ofNat 85899345920) (width := 5) (op := .PUSH5) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 5) rfl
  have r5 := r4.swap6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d8.head (by evm_ov)
  have d9 := d8.next (Nat.succ 32) rfl
  have r10 := r9.push1 (UInt256.ofNat 1) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup8 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.byte d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 104) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genCalldatacopy r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d20.head (by evm_ov)
  have d21 := d20.next (Nat.succ 32) rfl
  have r22 := r21.push1 (UInt256.ofNat 1) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.shr d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.pushConst (UInt256.ofNat 4294967296) (width := 5) (op := .PUSH5) (by decide) d25.head (by evm_ov)
  have d26 := d25.next (Nat.succ 5) rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup10 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.or d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.or d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 10) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.and d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.byte d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 82) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.push0 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genKeccak256 r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.dup2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup4 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.add d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 104) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.sub d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genCalldatacopy r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d47.head (by evm_ov)
  have d48 := d47.next (Nat.succ 32) rfl
  have r49 := r48.push1 (UInt256.ofNat 1) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.dup6 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 2) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.shr d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.pushConst (UInt256.ofNat 8589934592) (width := 5) (op := .PUSH5) (by decide) d52.head (by evm_ov)
  have d53 := d52.next (Nat.succ 5) rfl
  have r54 := r53.dup2 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup10 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.or d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.or d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push1 (UInt256.ofNat 10) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := RD.genMstore r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.and d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.byte d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 82) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.push0 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := RD.genKeccak256 r63 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9474_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9474) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9660) (leanSphincsCreation_block_9474_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9474_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9474 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9660`. -/
def leanSphincsCreation_block_9660_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9660`. -/
def leanSphincsCreation_block_9660_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 80)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 60)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 60)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 40)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 9660. -/
theorem leanSphincsCreation_block_9660 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9660) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9812) (leanSphincsCreation_block_9660_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9660_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 64 9660 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 40) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 104) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genCalldatacopy r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d10.head (by evm_ov)
  have d11 := d10.next (Nat.succ 32) rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup6 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 3) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shr d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.pushConst (UInt256.ofNat 12884901888) (width := 5) (op := .PUSH5) (by decide) d15.head (by evm_ov)
  have d16 := d15.next (Nat.succ 5) rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup10 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.or d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 10) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.byte d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 82) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genKeccak256 r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 60) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 104) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.sub d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genCalldatacopy r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d37.head (by evm_ov)
  have d38 := d37.next (Nat.succ 32) rfl
  have r39 := r38.push1 (UInt256.ofNat 1) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.dup6 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 4) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.shr d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.pushConst (UInt256.ofNat 17179869184) (width := 5) (op := .PUSH5) (by decide) d42.head (by evm_ov)
  have d43 := d42.next (Nat.succ 5) rfl
  have r44 := r43.dup2 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup10 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.or d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.or d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 10) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.and d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.byte d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 82) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := r52.push0 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := RD.genKeccak256 r53 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup2 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := RD.genMstore r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 80) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.dup4 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.add d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.swap1 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push1 (UInt256.ofNat 104) d60.head (by evm_ov)
  have d61 := d60.next 2 rfl
  have r62 := r61.sub d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := RD.genCalldatacopy r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup2 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9660_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9660) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9812) (leanSphincsCreation_block_9660_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9660_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9660 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9812`. -/
def leanSphincsCreation_block_9812_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 7))) (UInt256.ofNat 30064771072)) :: (UInt256.shiftRight x3 (UInt256.ofNat 7)) :: (UInt256.ofNat 1) :: (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) :: x2 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9812`. -/
def leanSphincsCreation_block_9812_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} : ByteArray :=
  (ee.calldata.write (x1 + (UInt256.ofNat 120)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 6))) (UInt256.ofNat 25769803776)).toByteArray.write 0 (ee.calldata.write (x1 + (UInt256.ofNat 100)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x0.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 6))) (UInt256.ofNat 25769803776)).toByteArray.write 0 (ee.calldata.write (x1 + (UInt256.ofNat 100)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x0.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x2.toNat)

/-- Automatically generated RD summary for bytecode block at pc 9812. -/
theorem leanSphincsCreation_block_9812 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9812) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10001) (leanSphincsCreation_block_9812_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_9812_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x0) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x2) rdata σ (k + 64) (C + ((178) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x0) + (3 + 3 * ((x0.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x0) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x0) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x0) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x0) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x2) + (3 + 3 * ((x2.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 128 9812 rfl
  have r1 := r0.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 5) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 21474836480) (width := 5) (op := .PUSH5) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 5) rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup10 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.or d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 10) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.byte d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 82) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push0 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genKeccak256 r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 100) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup4 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 104) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.sub d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genCalldatacopy r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d27.head (by evm_ov)
  have d28 := d27.next (Nat.succ 32) rfl
  have r29 := r28.push1 (UInt256.ofNat 1) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.dup6 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 6) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.shr d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.pushConst (UInt256.ofNat 25769803776) (width := 5) (op := .PUSH5) (by decide) d32.head (by evm_ov)
  have d33 := d32.next (Nat.succ 5) rfl
  have r34 := r33.dup2 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup10 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.or d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.or d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 10) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.and d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.byte d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 82) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.push0 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := RD.genKeccak256 r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup2 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (UInt256.ofNat 120) d46.head (by evm_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.dup4 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.add d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.swap1 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 104) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := RD.genCalldatacopy r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup2 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d54.head (by evm_ov)
  have d55 := d54.next (Nat.succ 32) rfl
  have r56 := r55.push1 (UInt256.ofNat 1) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.dup6 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push1 (UInt256.ofNat 7) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := r58.shr d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.pushConst (UInt256.ofNat 30064771072) (width := 5) (op := .PUSH5) (by decide) d59.head (by evm_ov)
  have d60 := d59.next (Nat.succ 5) rfl
  have r61 := r60.dup2 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup10 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.or d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.or d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9812_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9812) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10001) (leanSphincsCreation_block_9812_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_9812_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9812 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10001`. -/
def leanSphincsCreation_block_10001_stack {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 180) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) :: x6 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10001`. -/
def leanSphincsCreation_block_10001_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 9))) (UInt256.ofNat 38654705664)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 160)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 140)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 140)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x6.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 9))) (UInt256.ofNat 38654705664)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 160)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 140)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 140)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x6.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10001. -/
theorem leanSphincsCreation_block_10001 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10001) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10154) (leanSphincsCreation_block_10001_stack (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (leanSphincsCreation_block_10001_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)) (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x6) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((174) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x6) + (3 + 3 * ((x6.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x6) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x6) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x6) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 192 10001 rfl
  have r1 := r0.push1 (UInt256.ofNat 10) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.byte d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 82) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 140) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 104) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.sub d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genCalldatacopy r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 32) rfl
  have r19 := r18.push1 (UInt256.ofNat 1) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup6 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 8) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.shr d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.pushConst (UInt256.ofNat 34359738368) (width := 5) (op := .PUSH5) (by decide) d22.head (by evm_ov)
  have d23 := d22.next (Nat.succ 5) rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup10 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.or d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.or d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 10) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.and d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.byte d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 82) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.push0 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genKeccak256 r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup2 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genMstore r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 160) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.dup4 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.add d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 104) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.sub d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genCalldatacopy r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup2 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d44.head (by evm_ov)
  have d45 := d44.next (Nat.succ 32) rfl
  have r46 := r45.push1 (UInt256.ofNat 1) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := r46.dup6 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 9) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.shr d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.pushConst (UInt256.ofNat 38654705664) (width := 5) (op := .PUSH5) (by decide) d49.head (by evm_ov)
  have d50 := d49.next (Nat.succ 5) rfl
  have r51 := r50.dup2 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.dup10 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.or d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.or d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 10) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := RD.genMstore r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.and d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.byte d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 82) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  have r60 := r59.push0 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := RD.genKeccak256 r60 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup2 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push1 (UInt256.ofNat 180) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10001_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10001) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10154) (leanSphincsCreation_block_10001_stack (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (leanSphincsCreation_block_10001_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10001 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10154`. -/
def leanSphincsCreation_block_10154_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (x5 :: (UInt256.ofNat 1) :: (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) :: x4 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10154`. -/
def leanSphincsCreation_block_10154_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 220)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 11))) (UInt256.ofNat 47244640256)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 200)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 11))) (UInt256.ofNat 47244640256)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 200)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 104) x1).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 10154. -/
theorem leanSphincsCreation_block_10154 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10154) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10338) (leanSphincsCreation_block_10154_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10154_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw (UInt256.sub (UInt256.ofNat 104) x1) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x1) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 256 10154 rfl
  have r1 := r0.dup4 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 104) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.sub d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCalldatacopy r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup6 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 10) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pushConst (UInt256.ofNat 42949672960) (width := 5) (op := .PUSH5) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 5) rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup10 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.or d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.or d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 10) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.and d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.byte d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 82) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push0 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genKeccak256 r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup2 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 200) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.dup4 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 104) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.sub d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genCalldatacopy r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup2 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d34.head (by evm_ov)
  have d35 := d34.next (Nat.succ 32) rfl
  have r36 := r35.push1 (UInt256.ofNat 1) d35.head (by evm_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.dup6 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 11) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.shr d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.pushConst (UInt256.ofNat 47244640256) (width := 5) (op := .PUSH5) (by decide) d39.head (by evm_ov)
  have d40 := d39.next (Nat.succ 5) rfl
  have r41 := r40.dup2 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup10 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.or d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.or d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 10) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.and d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.byte d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 82) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.push0 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := RD.genKeccak256 r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.dup2 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push1 (UInt256.ofNat 220) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.dup4 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.add d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.swap1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push1 (UInt256.ofNat 104) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := r58.sub d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := RD.genCalldatacopy r59 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup2 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d61.head (by evm_ov)
  have d62 := d61.next (Nat.succ 32) rfl
  have r63 := r62.push1 (UInt256.ofNat 1) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.dup6 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10154_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10154) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10338) (leanSphincsCreation_block_10154_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10154_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10154 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10338`. -/
def leanSphincsCreation_block_10338_stack {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 14)) (UInt256.ofNat 1)) :: (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) :: x5 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10338`. -/
def leanSphincsCreation_block_10338_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 14))) (UInt256.ofNat 60129542144)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 260)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 13))) (UInt256.ofNat 55834574848)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 240)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)).toNat x3.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 13))) (UInt256.ofNat 55834574848)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 240)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)).toNat x3.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x5.toNat) (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10338. -/
theorem leanSphincsCreation_block_10338 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10338) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10496) (leanSphincsCreation_block_10338_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_10338_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x5) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((178) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) + (3 + 3 * ((x3.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x5) + (3 + 3 * ((x5.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x5) (UInt256.ofNat 10) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 320 10338 rfl
  have r1 := r0.push1 (UInt256.ofNat 12) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.shr d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 51539607552) (width := 5) (op := .PUSH5) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 5) rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup10 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.or d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.or d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 10) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.byte d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 82) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push0 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genKeccak256 r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 240) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup4 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 104) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genCalldatacopy r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d24.head (by evm_ov)
  have d25 := d24.next (Nat.succ 32) rfl
  have r26 := r25.push1 (UInt256.ofNat 1) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup6 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 13) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.shr d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.pushConst (UInt256.ofNat 55834574848) (width := 5) (op := .PUSH5) (by decide) d29.head (by evm_ov)
  have d30 := d29.next (Nat.succ 5) rfl
  have r31 := r30.dup2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup10 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.or d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.or d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 10) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := RD.genMstore r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.and d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.byte d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 82) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.push0 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := RD.genKeccak256 r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup2 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMstore r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 260) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.dup4 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.add d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.swap1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 104) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.sub d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genCalldatacopy r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup2 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d51.head (by evm_ov)
  have d52 := d51.next (Nat.succ 32) rfl
  have r53 := r52.push1 (UInt256.ofNat 1) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.dup6 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 14) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.shr d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.pushConst (UInt256.ofNat 60129542144) (width := 5) (op := .PUSH5) (by decide) d56.head (by evm_ov)
  have d57 := d56.next (Nat.succ 5) rfl
  have r58 := r57.dup2 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup10 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.or d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.or d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 10) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.and d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10338_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10338) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10496) (leanSphincsCreation_block_10338_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_10338_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10338 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10496`. -/
def leanSphincsCreation_block_10496_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) :: (x3 + (UInt256.ofNat 320)) :: x4 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10496`. -/
def leanSphincsCreation_block_10496_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 16))) (UInt256.ofNat 68719476736)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 300)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 280)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 280)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 16))) (UInt256.ofNat 68719476736)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 300)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 280)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 280)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10496. -/
theorem leanSphincsCreation_block_10496 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10496) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10651) (leanSphincsCreation_block_10496_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10496_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((174) + (memExpansionCost aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 384 10496 rfl
  have r1 := r0.byte d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 82) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genKeccak256 r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 280) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 104) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genCalldatacopy r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 32) rfl
  have r16 := r15.push1 (UInt256.ofNat 1) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 15) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shr d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pushConst (UInt256.ofNat 64424509440) (width := 5) (op := .PUSH5) (by decide) d19.head (by evm_ov)
  have d20 := d19.next (Nat.succ 5) rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup10 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.or d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.or d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 10) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.and d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.byte d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 82) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.push0 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genKeccak256 r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genMstore r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (UInt256.ofNat 300) d33.head (by evm_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.dup4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap1 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 104) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.sub d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genCalldatacopy r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup2 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d41.head (by evm_ov)
  have d42 := d41.next (Nat.succ 32) rfl
  have r43 := r42.push1 (UInt256.ofNat 1) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := r43.dup6 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 16) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.shr d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.pushConst (UInt256.ofNat 68719476736) (width := 5) (op := .PUSH5) (by decide) d46.head (by evm_ov)
  have d47 := d46.next (Nat.succ 5) rfl
  have r48 := r47.dup2 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup10 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.or d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.or d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 10) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.and d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.byte d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (UInt256.ofNat 82) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.push0 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := RD.genKeccak256 r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup2 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := RD.genMstore r59 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push2 (UInt256.ofNat 320) d60.head (by evm_ov)
  have d61 := d60.next 3 rfl
  have r62 := r61.dup4 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.add d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.swap1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10496_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10496) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10651) (leanSphincsCreation_block_10496_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10496_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10496 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10651`. -/
def leanSphincsCreation_block_10651_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 81604378624) :: (UInt256.shiftRight x5 (UInt256.ofNat 19)) :: (UInt256.ofNat 1) :: (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) :: (UInt256.ofNat 380) :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10651`. -/
def leanSphincsCreation_block_10651_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 360)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 18))) (UInt256.ofNat 77309411328)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 340)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 104) x0).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 104) x0).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 18))) (UInt256.ofNat 77309411328)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 340)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 104) x0).toNat x2.toNat) (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 104) x0).toNat x2.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat) (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 18)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 18)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 10651. -/
theorem leanSphincsCreation_block_10651 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10651) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10845) (leanSphincsCreation_block_10651_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10651_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 18)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 18)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw (UInt256.sub (UInt256.ofNat 104) x0) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 18)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 104) x0) x2) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 18)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 18)) (UInt256.ofNat 1)) (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 448 10651 rfl
  have r1 := r0.push1 (UInt256.ofNat 104) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.sub d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genCalldatacopy r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 17) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shr d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pushConst (UInt256.ofNat 73014444032) (width := 5) (op := .PUSH5) (by decide) d9.head (by evm_ov)
  have d10 := d9.next (Nat.succ 5) rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup10 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.or d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.or d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 10) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.byte d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 82) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genKeccak256 r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 340) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.dup4 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 104) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.sub d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := RD.genCalldatacopy r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d31.head (by evm_ov)
  have d32 := d31.next (Nat.succ 32) rfl
  have r33 := r32.push1 (UInt256.ofNat 1) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.dup6 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 18) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.shr d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.pushConst (UInt256.ofNat 77309411328) (width := 5) (op := .PUSH5) (by decide) d36.head (by evm_ov)
  have d37 := d36.next (Nat.succ 5) rfl
  have r38 := r37.dup2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup10 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.or d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.or d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 10) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := RD.genMstore r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.and d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.byte d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push1 (UInt256.ofNat 82) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := r46.push0 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genKeccak256 r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genMstore r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push2 (UInt256.ofNat 360) d50.head (by evm_ov)
  have d51 := d50.next 3 rfl
  have r52 := r51.dup4 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.add d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.swap1 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 104) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.sub d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := RD.genCalldatacopy r56 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push2 (UInt256.ofNat 380) d57.head (by evm_ov)
  have d58 := d57.next 3 rfl
  have r59 := r58.pushConst (UInt256.ofNat 19106684158513448140113779173033920830158410860812943413127049460778390257664) (width := 32) (op := .PUSH32) (by decide) d58.head (by evm_ov)
  have d59 := d58.next (Nat.succ 32) rfl
  have r60 := r59.push1 (UInt256.ofNat 1) d59.head (by evm_ov)
  have d60 := d59.next 2 rfl
  have r61 := r60.dup6 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 19) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.shr d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.pushConst (UInt256.ofNat 81604378624) (width := 5) (op := .PUSH5) (by decide) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10651_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10651) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10845) (leanSphincsCreation_block_10651_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10651_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10651 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10845`. -/
def leanSphincsCreation_block_10845_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor (UInt256.shiftRight x7 (UInt256.ofNat 20)) x8) x9).toByteArray.write 0 (ee.calldata.write (x5 + x4).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x8 x1) x0).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 x1) x0).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x6.toNat) (UInt256.ofNat 10).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10845`. -/
def leanSphincsCreation_block_10845_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor (UInt256.shiftRight x7 (UInt256.ofNat 20)) x8) x9).toByteArray.write 0 (ee.calldata.write (x5 + x4).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 82) ((UInt256.lor (UInt256.lor x8 x1) x0).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 x1) x0).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x6.toNat) (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10845. -/
theorem leanSphincsCreation_block_10845 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x10 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10845) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x10 (leanSphincsCreation_block_10845_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (leanSphincsCreation_block_10845_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9)) (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x6) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) rdata σ (k + 30) (C + ((84) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x6) + (3 + 3 * ((x6.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x6) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 104) (UInt256.byteAt (UInt256.land x1 x2) x3)) x6) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 82)) + (30 + 6 * (((UInt256.ofNat 82).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9474) rfl).drop 512 10845 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup10 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.or d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.or d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 10) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.byte d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 82) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genKeccak256 r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 104) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genCalldatacopy r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 20) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.shr d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.or d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.or d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 10) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 82) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.push0 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genKeccak256 r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.jump d29.head (j tail x10 hvalid) (by evm_ov)
  exact RD.normalizeCounters r30 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10845_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x10 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10845) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x10 (leanSphincsCreation_block_10845_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (leanSphincsCreation_block_10845_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10845 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

end leanSphincsCreationBlocks
