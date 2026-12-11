import Reasoning.Reach
import Reasoning.Initcode
import LeanSphincs.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanSphincs.leanSphincsCreationBytecode

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8752`. -/
def leanSphincsCreation_block_8752_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 136)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 616)).toNat 32)) :: (UInt256.ofNat 8784) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8752`. -/
def leanSphincsCreation_block_8752_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 15378636851831057204693021446466362761762419838405387411490460376050962530304).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 730).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8752. -/
theorem leanSphincsCreation_block_8752 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8752) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8752_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8752_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 730) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 730) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 730) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8752) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 730) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 15378636851831057204693021446466362761762419838405387411490460376050962530304) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 8784) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 616) d7.head (by evm_ov)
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
theorem leanSphincsCreation_block_8752_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8752) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8752_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8752_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8752 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8810`. -/
def leanSphincsCreation_block_8810_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 140)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + x2).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8810`. -/
def leanSphincsCreation_block_8810_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 15830949700414323593066345606656549901814255716005545864769591563581873192960).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 748).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8810. -/
theorem leanSphincsCreation_block_8810 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8810) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8810_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8810_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 748) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (UInt256.ofNat 748) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 748) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8810) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 748) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 15830949700414323593066345606656549901814255716005545864769591563581873192960) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.calldataload d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 140) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 885) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jump d12.head (j tail (UInt256.ofNat 885) hvalid) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8810_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 885) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8810) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 885) (leanSphincsCreation_block_8810_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8810_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8810 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8861`. -/
def leanSphincsCreation_block_8861_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 96) (UInt256.ofNat 688) (x0.toByteArray.write 0 mem (UInt256.ofNat 766).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8861`. -/
def leanSphincsCreation_block_8861_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 766).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8861. -/
theorem leanSphincsCreation_block_8861 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8861) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_8861_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincsCreation_block_8861_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 766) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 688)) rdata σ (k + 8) (C + ((24) + (memExpansionCost aw (UInt256.ofNat 766) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 766) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 688)) + (30 + 6 * (((UInt256.ofNat 688).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8861) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 766) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 688) d3.head (by evm_ov)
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
theorem leanSphincsCreation_block_8861_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x1 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8861) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x1 (leanSphincsCreation_block_8861_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincsCreation_block_8861_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8861 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 8874. -/
theorem leanSphincsCreation_block_8874 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8874) R mem aw rdata σ k C)
    : RDret fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) g s0 σ (((⟨0⟩ : UInt256).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8874) rfl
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

/-- Final stack for bytecode block summary `leanSphincsCreation_block_8882`. -/
def leanSphincsCreation_block_8882_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 18)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 2)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) :: (UInt256.ofNat 18) :: x2 :: (UInt256.ofNat 18) :: x1 :: x3 :: (UInt256.ofNat 21474836480) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_8882`. -/
def leanSphincsCreation_block_8882_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 18)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8882. -/
theorem leanSphincsCreation_block_8882 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8882) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9068) (leanSphincsCreation_block_8882_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8882_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 64) (C + ((176) + (memExpansionCost aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 8882) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 18) d2.head (by evm_ov)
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
  have r9 := r8.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d8.head (by evm_ov)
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
  have r17 := r16.push1 (UInt256.ofNat 98) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genCalldatacopy r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d20.head (by evm_ov)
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
  have r31 := r30.push1 (UInt256.ofNat 8) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.and d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.byte d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 76) d34.head (by evm_ov)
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
  have r44 := r43.push1 (UInt256.ofNat 98) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.sub d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genCalldatacopy r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d47.head (by evm_ov)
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
  have r58 := r57.push1 (UInt256.ofNat 8) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := RD.genMstore r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.and d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.byte d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 76) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.push0 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := RD.genKeccak256 r63 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_8882_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8882) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9068) (leanSphincsCreation_block_8882_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_8882_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_8882 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9068`. -/
def leanSphincsCreation_block_9068_stack {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x5 (UInt256.ofNat 5)) :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9068`. -/
def leanSphincsCreation_block_9068_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 72)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 54)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 54)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 9068. -/
theorem leanSphincsCreation_block_9068 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9068) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9221) (leanSphincsCreation_block_9068_stack (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9068_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 8882) rfl).drop 64 9068 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 36) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 98) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genCalldatacopy r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d10.head (by evm_ov)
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
  have r21 := r20.push1 (UInt256.ofNat 8) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.byte d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 76) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genKeccak256 r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 54) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 98) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.sub d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genCalldatacopy r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 72) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d37.head (by evm_ov)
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
  have r48 := r47.push1 (UInt256.ofNat 8) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.and d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.byte d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap2 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push1 (UInt256.ofNat 76) d52.head (by evm_ov)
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
  have r60 := r59.push1 (UInt256.ofNat 98) d59.head (by evm_ov)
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
theorem leanSphincsCreation_block_9068_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9068) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9221) (leanSphincsCreation_block_9068_stack (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9068_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9068 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9221`. -/
def leanSphincsCreation_block_9221_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9221`. -/
def leanSphincsCreation_block_9221_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x0 x1) x2).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9221. -/
theorem leanSphincsCreation_block_9221 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x3 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9221) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x3 (leanSphincsCreation_block_9221_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincsCreation_block_9221_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 9) (C + ((28) + (memExpansionCost aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 8882) rfl).drop 128 9221 rfl
  have r1 := r0.or d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.or d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 8) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 76) d4.head (by evm_ov)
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
theorem leanSphincsCreation_block_9221_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x3 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9221) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x3 (leanSphincsCreation_block_9221_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincsCreation_block_9221_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9221 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9232`. -/
def leanSphincsCreation_block_9232_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 18)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 2)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) :: (UInt256.ofNat 18) :: x2 :: (UInt256.ofNat 18) :: x1 :: x3 :: (UInt256.ofNat 77309411328) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9232`. -/
def leanSphincsCreation_block_9232_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 18)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9232. -/
theorem leanSphincsCreation_block_9232 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9232) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9418) (leanSphincsCreation_block_9232_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9232_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 64) (C + ((176) + (memExpansionCost aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 18) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.pushConst (UInt256.ofNat 77309411328) (width := 5) (op := .PUSH5) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 5) rfl
  have r5 := r4.swap6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d8.head (by evm_ov)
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
  have r17 := r16.push1 (UInt256.ofNat 98) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genCalldatacopy r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d20.head (by evm_ov)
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
  have r31 := r30.push1 (UInt256.ofNat 8) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.and d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.byte d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 76) d34.head (by evm_ov)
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
  have r44 := r43.push1 (UInt256.ofNat 98) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.sub d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genCalldatacopy r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d47.head (by evm_ov)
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
  have r58 := r57.push1 (UInt256.ofNat 8) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := RD.genMstore r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.and d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.byte d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 76) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.push0 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := RD.genKeccak256 r63 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9232_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9232) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9418) (leanSphincsCreation_block_9232_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincsCreation_block_9232_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9232 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9418`. -/
def leanSphincsCreation_block_9418_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9418`. -/
def leanSphincsCreation_block_9418_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 72)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 54)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 4))) (UInt256.ofNat 17179869184)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 54)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 3))) (UInt256.ofNat 12884901888)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 36)).toNat (x0.toByteArray.write 0 mem x1.toNat 32) (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 9418. -/
theorem leanSphincsCreation_block_9418 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9418) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9570) (leanSphincsCreation_block_9418_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9418_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 3)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 4)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl).drop 64 9418 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 36) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 98) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genCalldatacopy r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d10.head (by evm_ov)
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
  have r21 := r20.push1 (UInt256.ofNat 8) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.byte d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 76) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genKeccak256 r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 54) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 98) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.sub d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genCalldatacopy r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d37.head (by evm_ov)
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
  have r48 := r47.push1 (UInt256.ofNat 8) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.and d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.byte d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 76) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := r52.push0 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := RD.genKeccak256 r53 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup2 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := RD.genMstore r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 72) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.dup4 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.add d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.swap1 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push1 (UInt256.ofNat 98) d60.head (by evm_ov)
  have d61 := d60.next 2 rfl
  have r62 := r61.sub d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := RD.genCalldatacopy r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup2 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9418_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9418) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9570) (leanSphincsCreation_block_9418_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9418_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9418 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9570`. -/
def leanSphincsCreation_block_9570_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 7))) (UInt256.ofNat 30064771072)) :: (UInt256.shiftRight x3 (UInt256.ofNat 7)) :: (UInt256.ofNat 1) :: (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) :: x2 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9570`. -/
def leanSphincsCreation_block_9570_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} : ByteArray :=
  (ee.calldata.write (x1 + (UInt256.ofNat 108)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 6))) (UInt256.ofNat 25769803776)).toByteArray.write 0 (ee.calldata.write (x1 + (UInt256.ofNat 90)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x0.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 6))) (UInt256.ofNat 25769803776)).toByteArray.write 0 (ee.calldata.write (x1 + (UInt256.ofNat 90)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x4 (UInt256.shiftRight x3 (UInt256.ofNat 5))) (UInt256.ofNat 21474836480)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x0.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x2.toNat)

/-- Automatically generated RD summary for bytecode block at pc 9570. -/
theorem leanSphincsCreation_block_9570 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9570) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9759) (leanSphincsCreation_block_9570_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_9570_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) (M (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x0) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x2) rdata σ (k + 64) (C + ((178) + (memExpansionCost aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x0) + (3 + 3 * ((x0.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x0) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x0) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x0) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 5)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x0) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x3 (UInt256.ofNat 6)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x2) + (3 + 3 * ((x2.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl).drop 128 9570 rfl
  have r1 := r0.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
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
  have r11 := r10.push1 (UInt256.ofNat 8) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.byte d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 76) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push0 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genKeccak256 r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 90) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup4 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 98) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.sub d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genCalldatacopy r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d27.head (by evm_ov)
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
  have r38 := r37.push1 (UInt256.ofNat 8) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.and d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.byte d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 76) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.push0 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := RD.genKeccak256 r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup2 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (UInt256.ofNat 108) d46.head (by evm_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.dup4 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.add d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.swap1 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 98) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := RD.genCalldatacopy r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup2 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d54.head (by evm_ov)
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
theorem leanSphincsCreation_block_9570_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9570) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9759) (leanSphincsCreation_block_9570_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_9570_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9570 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9759`. -/
def leanSphincsCreation_block_9759_stack {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 162) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) :: x6 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9759`. -/
def leanSphincsCreation_block_9759_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 9))) (UInt256.ofNat 38654705664)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 144)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 126)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 126)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x6.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 9))) (UInt256.ofNat 38654705664)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 144)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 126)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x8 (UInt256.shiftRight x7 (UInt256.ofNat 8))) (UInt256.ofNat 34359738368)).toByteArray.write 0 (ee.calldata.write (x5 + (UInt256.ofNat 126)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land x1 x2) x3).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)).toNat x4.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x6.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9759. -/
theorem leanSphincsCreation_block_9759 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9759) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9912) (leanSphincsCreation_block_9759_stack (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (leanSphincsCreation_block_9759_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)) (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x6) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((174) + (memExpansionCost aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x6) + (3 + 3 * ((x6.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x6) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x6) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land x1 x2) x3) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 x2) x3)) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 8)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x6) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x7 (UInt256.ofNat 9)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl).drop 192 9759 rfl
  have r1 := r0.push1 (UInt256.ofNat 8) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.byte d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 76) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 126) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 98) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.sub d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genCalldatacopy r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d17.head (by evm_ov)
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
  have r28 := r27.push1 (UInt256.ofNat 8) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.and d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.byte d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 76) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.push0 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genKeccak256 r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup2 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genMstore r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 144) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.dup4 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.add d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 98) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.sub d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genCalldatacopy r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup2 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d44.head (by evm_ov)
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
  have r55 := r54.push1 (UInt256.ofNat 8) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := RD.genMstore r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.and d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.byte d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 76) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  have r60 := r59.push0 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := RD.genKeccak256 r60 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup2 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push1 (UInt256.ofNat 162) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9759_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9759) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9912) (leanSphincsCreation_block_9759_stack (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (leanSphincsCreation_block_9759_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9759 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_9912`. -/
def leanSphincsCreation_block_9912_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (x5 :: (UInt256.ofNat 1) :: (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) :: x4 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_9912`. -/
def leanSphincsCreation_block_9912_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (ee.calldata.write (x3 + (UInt256.ofNat 198)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 11))) (UInt256.ofNat 47244640256)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 180)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 11))) (UInt256.ofNat 47244640256)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 180)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 10))) (UInt256.ofNat 42949672960)).toByteArray.write 0 (ee.calldata.write (x3 + x0).toNat mem (UInt256.sub (UInt256.ofNat 98) x1).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat)

/-- Automatically generated RD summary for bytecode block at pc 9912. -/
theorem leanSphincsCreation_block_9912 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9912) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10096) (leanSphincsCreation_block_9912_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9912_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw (UInt256.sub (UInt256.ofNat 98) x1) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x1) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 10)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 11)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl).drop 256 9912 rfl
  have r1 := r0.dup4 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 98) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.sub d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCalldatacopy r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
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
  have r18 := r17.push1 (UInt256.ofNat 8) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.and d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.byte d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 76) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push0 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genKeccak256 r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup2 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 180) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.dup4 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 98) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.sub d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genCalldatacopy r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup2 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d34.head (by evm_ov)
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
  have r45 := r44.push1 (UInt256.ofNat 8) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.and d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.byte d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 76) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.push0 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := RD.genKeccak256 r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.dup2 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push1 (UInt256.ofNat 198) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.dup4 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.add d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.swap1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push1 (UInt256.ofNat 98) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := r58.sub d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := RD.genCalldatacopy r59 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup2 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d61.head (by evm_ov)
  have d62 := d61.next (Nat.succ 32) rfl
  have r63 := r62.push1 (UInt256.ofNat 1) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.dup6 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_9912_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9912) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10096) (leanSphincsCreation_block_9912_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_9912_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_9912 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10096`. -/
def leanSphincsCreation_block_10096_stack {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 14)) (UInt256.ofNat 1)) :: (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) :: x5 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10096`. -/
def leanSphincsCreation_block_10096_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 14))) (UInt256.ofNat 60129542144)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 234)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 13))) (UInt256.ofNat 55834574848)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 216)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)).toNat x3.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x6 (UInt256.ofNat 13))) (UInt256.ofNat 55834574848)).toByteArray.write 0 (ee.calldata.write (x4 + (UInt256.ofNat 216)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x7 (UInt256.shiftRight x0 (UInt256.ofNat 12))) (UInt256.ofNat 51539607552)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)).toNat x3.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x5.toNat) (UInt256.ofNat 8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10096. -/
theorem leanSphincsCreation_block_10096 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10096) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10253) (leanSphincsCreation_block_10096_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_10096_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x5) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((178) + (memExpansionCost aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) + (3 + 3 * ((x3.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x5) + (3 + 3 * ((x5.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 12)) x1) x2)) x3) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x6 (UInt256.ofNat 13)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x5) (UInt256.ofNat 8) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl).drop 320 10096 rfl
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
  have r8 := r7.push1 (UInt256.ofNat 8) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.byte d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 76) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push0 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genKeccak256 r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 216) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup4 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 98) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genCalldatacopy r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d24.head (by evm_ov)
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
  have r35 := r34.push1 (UInt256.ofNat 8) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := RD.genMstore r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.and d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.byte d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 76) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.push0 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := RD.genKeccak256 r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup2 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMstore r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 234) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.dup4 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.add d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.swap1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 98) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.sub d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genCalldatacopy r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup2 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d51.head (by evm_ov)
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
  have r62 := r61.push1 (UInt256.ofNat 8) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.and d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10096_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10096) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10253) (leanSphincsCreation_block_10096_stack (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_10096_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10096 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10253`. -/
def leanSphincsCreation_block_10253_stack {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) :: (x3 + (UInt256.ofNat 288)) :: x4 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10253`. -/
def leanSphincsCreation_block_10253_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 16))) (UInt256.ofNat 68719476736)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 270)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 252)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 252)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 16))) (UInt256.ofNat 68719476736)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 270)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 252)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 15))) (UInt256.ofNat 64424509440)).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 252)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) mem).toByteArray.write 0 mem (UInt256.byteAt x0 x1).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10253. -/
theorem leanSphincsCreation_block_10253 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10253) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10407) (leanSphincsCreation_block_10253_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10253_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((174) + (memExpansionCost aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt x0 x1) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt x0 x1)) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 15)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 16)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl).drop 384 10253 rfl
  have r1 := r0.byte d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 76) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genKeccak256 r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 252) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 98) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genCalldatacopy r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d14.head (by evm_ov)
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
  have r25 := r24.push1 (UInt256.ofNat 8) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.and d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.byte d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 76) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.push0 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genKeccak256 r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genMstore r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (UInt256.ofNat 270) d33.head (by evm_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.dup4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap1 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 98) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.sub d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genCalldatacopy r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup2 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d41.head (by evm_ov)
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
  have r52 := r51.push1 (UInt256.ofNat 8) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.and d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.byte d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (UInt256.ofNat 76) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.push0 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := RD.genKeccak256 r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup2 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := RD.genMstore r59 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push2 (UInt256.ofNat 288) d60.head (by evm_ov)
  have d61 := d60.next 3 rfl
  have r62 := r61.dup4 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.add d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.swap1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10253_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10253) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10407) (leanSphincsCreation_block_10253_stack (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (leanSphincsCreation_block_10253_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10253 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10407`. -/
def leanSphincsCreation_block_10407_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor (UInt256.shiftRight x5 (UInt256.ofNat 18)) x6) x7).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 306)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 98) x0).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 98) x0).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10407`. -/
def leanSphincsCreation_block_10407_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor (UInt256.shiftRight x5 (UInt256.ofNat 18)) x6) x7).toByteArray.write 0 (ee.calldata.write (x3 + (UInt256.ofNat 306)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 98) x0).toNat x2.toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x6 (UInt256.shiftRight x5 (UInt256.ofNat 17))) (UInt256.ofNat 73014444032)).toByteArray.write 0 (ee.calldata.write x1.toNat mem (UInt256.sub (UInt256.ofNat 98) x0).toNat x2.toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat x4.toNat) (UInt256.ofNat 8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10407. -/
theorem leanSphincsCreation_block_10407 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x8 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10407) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x8 (leanSphincsCreation_block_10407_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_10407_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) (M (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x0) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 40) (C + ((111) + (memExpansionCost aw (UInt256.sub (UInt256.ofNat 98) x0) x2) + (3 + 3 * ((x2.toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.sub (UInt256.ofNat 98) x0) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.sub (UInt256.ofNat 98) x0) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x0) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x0) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) + (3 + 3 * ((x4.toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x0) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.sub (UInt256.ofNat 98) x0) x2) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 17)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) x4) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 9232) rfl).drop 448 10407 rfl
  have r1 := r0.push1 (UInt256.ofNat 98) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.sub d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genCalldatacopy r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 306) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.pushConst (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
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
  have r15 := r14.push1 (UInt256.ofNat 8) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.byte d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 76) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push0 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genKeccak256 r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 98) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.sub d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genCalldatacopy r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 18) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.shr d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.or d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.or d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 8) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := RD.genMstore r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (UInt256.ofNat 76) d35.head (by evm_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.push0 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genKeccak256 r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap1 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.jump d39.head (j tail x8 hvalid) (by evm_ov)
  exact RD.normalizeCounters r40 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10407_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains x8 = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10407) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 x8 (leanSphincsCreation_block_10407_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (leanSphincsCreation_block_10407_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10407 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10495_taken`. -/
def leanSphincsCreation_block_10495_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x0 :: x4 :: x1 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 10495. -/
theorem leanSphincsCreation_block_10495_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 5646) x5) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 8848) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10495) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8848) (leanSphincsCreation_block_10495_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 10) (C + ((35))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 10495) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 5646) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 8848) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (j tail (UInt256.ofNat 8848) hvalid) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10495_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 5646) x5) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 8848) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10495) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 8848) (leanSphincsCreation_block_10495_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10495_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10495_fallthrough`. -/
def leanSphincsCreation_block_10495_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x0 :: x4 :: x1 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 10495. -/
theorem leanSphincsCreation_block_10495_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 5646) x5) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10495) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10509) (leanSphincsCreation_block_10495_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 10) (C + ((35))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 10495) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 5646) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 8848) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10495_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 5646) x5) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10495) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10509) (leanSphincsCreation_block_10495_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10495_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10509`. -/
def leanSphincsCreation_block_10509_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 316912650057057350374175801344) :: x2 :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 132) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168).toByteArray.write 0 ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)) :: (UInt256.ofNat 11221) :: (UInt256.lor (UInt256.lor (UInt256.land (UInt256.shiftLeft x1 (UInt256.ofNat 64)) (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)) (UInt256.land (UInt256.shiftLeft (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 132) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168).toByteArray.write 0 ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)) (UInt256.ofNat 32)) (UInt256.ofNat 170141163178059628080016879768632819712))) (UInt256.land (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 132) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168).toByteArray.write 0 ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)) (UInt256.ofNat 571849066284996100096))) :: (UInt256.ofNat 11242) :: (UInt256.ofNat 158456325028528675187087900672) :: (UInt256.lor (UInt256.land (UInt256.shiftLeft x1 (UInt256.ofNat 64)) (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)) (UInt256.land (UInt256.shiftLeft (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 132) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168).toByteArray.write 0 ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)) (UInt256.ofNat 32)) (UInt256.ofNat 170141163178059628080016879768632819712))) :: (UInt256.ofNat 11264) :: (UInt256.ofNat 11390) :: (UInt256.ofNat 11445) :: (UInt256.ofNat 748288838313422294120445090675765434739024549904384) :: (UInt256.ofNat 5322) :: (UInt256.ofNat 262143) :: (UInt256.land (UInt256.shiftLeft x1 (UInt256.ofNat 64)) (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 132) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168).toByteArray.write 0 ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)) :: x2 :: (UInt256.ofNat 11460) :: x1 :: (UInt256.ofNat 115792089237316195423570985008687907853269979473343705504629955477416800419840) :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10509`. -/
def leanSphincsCreation_block_10509_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 (x1.toByteArray.write 0 (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168).toByteArray.write 0 ((UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 96).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10509. -/
theorem leanSphincsCreation_block_10509 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 22 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10509) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10800) (leanSphincsCreation_block_10509_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_10509_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) (M (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 132)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((186) + (memExpansionCost aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 132)) + (30 + 6 * (((UInt256.ofNat 132).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 132)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 132)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 10495) rfl).drop 10 10509 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 11460) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269979473343705504629955477416800419840) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.swap5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.calldataload d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 18) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 36) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 71422004411879683261642873659165659602803268311349049198266700507407003952) (width := 31) (op := .PUSH31) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 31) rfl
  have r16 := r15.push1 (UInt256.ofNat 54) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 35399355363063220224258851329324649089439523045592851825953031274988909573168) (width := 32) (op := .PUSH32) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 32) rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 96) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 128) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 132) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.push0 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genKeccak256 r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup4 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push0 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genMstore r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.pushConst (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800) (width := 32) (op := .PUSH32) (by decide) d31.head (by evm_ov)
  have d32 := d31.next (Nat.succ 32) rfl
  have r33 := r32.dup5 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 64) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.shl d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.and d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.pushConst (UInt256.ofNat 262143) (width := 3) (op := .PUSH3) (by decide) d36.head (by evm_ov)
  have d37 := d36.next (Nat.succ 3) rfl
  have r38 := r37.push2 (UInt256.ofNat 5322) d37.head (by evm_ov)
  have d38 := d37.next 3 rfl
  have r39 := r38.pushConst (UInt256.ofNat 748288838313422294120445090675765434739024549904384) (width := 22) (op := .PUSH22) (by decide) d38.head (by evm_ov)
  have d39 := d38.next (Nat.succ 22) rfl
  have r40 := r39.push2 (UInt256.ofNat 11445) d39.head (by evm_ov)
  have d40 := d39.next 3 rfl
  have r41 := r40.push2 (UInt256.ofNat 11390) d40.head (by evm_ov)
  have d41 := d40.next 3 rfl
  have r42 := r41.push2 (UInt256.ofNat 11264) d41.head (by evm_ov)
  have d42 := d41.next 3 rfl
  have r43 := r42.pushConst (UInt256.ofNat 170141163178059628080016879768632819712) (width := 16) (op := .PUSH16) (by decide) d42.head (by evm_ov)
  have d43 := d42.next (Nat.succ 16) rfl
  have r44 := r43.dup9 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 32) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.shl d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.and d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup8 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.or d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.dup12 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 96) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := RD.genMstore r51 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.pushConst (UInt256.ofNat 158456325028528675187087900672) (width := 13) (op := .PUSH13) (by decide) d52.head (by evm_ov)
  have d53 := d52.next (Nat.succ 13) rfl
  have r54 := r53.push2 (UInt256.ofNat 11242) d53.head (by evm_ov)
  have d54 := d53.next 3 rfl
  have r55 := r54.dup12 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push2 (UInt256.ofNat 11221) d55.head (by evm_ov)
  have d56 := d55.next 3 rfl
  have r57 := r56.dup13 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.pushConst (UInt256.ofNat 571849066284996100096) (width := 9) (op := .PUSH9) (by decide) d57.head (by evm_ov)
  have d58 := d57.next (Nat.succ 9) rfl
  have r59 := r58.dup2 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.and d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup7 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.or d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.swap3 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.pushConst (UInt256.ofNat 316912650057057350374175801344) (width := 13) (op := .PUSH13) (by decide) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10509_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 22 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10509) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10800) (leanSphincsCreation_block_10509_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_10509_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10509 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10800`. -/
def leanSphincsCreation_block_10800_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x2 (UInt256.ofNat 246)) :: (UInt256.lor x4 (UInt256.ofNat 237684487542793012780631851008)) :: (x1 + (UInt256.ofNat 18)) :: (UInt256.ofNat 10818) :: x1 :: (UInt256.ofNat 2988) :: (UInt256.ofNat 1023) :: (UInt256.lor x4 (UInt256.ofNat 237684487542793012780631851008)) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10800`. -/
def leanSphincsCreation_block_10800_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  ((UInt256.lor x4 x0).toByteArray.write 0 mem (UInt256.ofNat 104).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10800. -/
theorem leanSphincsCreation_block_10800 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10800) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_10800_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_10800_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (UInt256.ofNat 104) (⟨32⟩ : UInt256)) rdata σ (k + 20) (C + ((65) + (memExpansionCost aw (UInt256.ofNat 104) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 10495) rfl).drop 74 10800 rfl
  have r1 := r0.dup5 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.or d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 104) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1023) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push2 (UInt256.ofNat 2988) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.pushConst (UInt256.ofNat 237684487542793012780631851008) (width := 13) (op := .PUSH13) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 13) rfl
  have r8 := r7.dup7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 10818) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.push1 (UInt256.ofNat 18) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup6 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup8 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 246) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.shr d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 169) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jump d19.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r20 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10800_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10800) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_10800_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_10800_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10800 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10844`. -/
def leanSphincsCreation_block_10844_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 1024) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 236)) x3)) :: x4 :: (x1 + (UInt256.ofNat 216)) :: (UInt256.ofNat 10844) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10844`. -/
def leanSphincsCreation_block_10844_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 136).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10844. -/
theorem leanSphincsCreation_block_10844 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10844) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_10844_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_10844_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 136) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 136) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 10844) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 136) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 10844) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push1 (UInt256.ofNat 216) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup6 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 236) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 1024) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10844_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10844) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_10844_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_10844_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10844 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

end leanSphincsCreationBlocks
