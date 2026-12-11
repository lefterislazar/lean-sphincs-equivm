import Reasoning.Reach
import LeanSphincs.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsBlocks

set_option maxRecDepth 10000

/-- Final memory for bytecode block summary `leanSphincs_block_0_taken`. -/
def leanSphincs_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem leanSphincs_block_0_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 3)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 16) R (leanSphincs_block_0_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 3) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 16) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 16) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_0_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 3)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 16) R (leanSphincs_block_0_taken_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `leanSphincs_block_0_fallthrough`. -/
def leanSphincs_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem leanSphincs_block_0_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 3)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 13) R (leanSphincs_block_0_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 3) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 16) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_0_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 3)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 13) R (leanSphincs_block_0_fallthrough_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13. -/
theorem leanSphincs_block_13 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 13) R mem aw rdata σ k C)
    : RDrev fork LeanSphincs.leanSphincsBytecode g s0 := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 0) rfl).drop 8 13 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 16. -/
theorem leanSphincs_block_16_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4076699288) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 16) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 35) R mem aw rdata σ (k + 9) (C + ((31))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 16) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 224) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (UInt256.ofNat 4076699288) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 35) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 35) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_16_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4076699288) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 16) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 35) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_16_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 16. -/
theorem leanSphincs_block_16_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4076699288) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 16) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 32) R mem aw rdata σ (k + 9) (C + ((31))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 16) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 224) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (UInt256.ofNat 4076699288) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 35) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_16_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4076699288) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 16) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 32) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_16_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 32. -/
theorem leanSphincs_block_32 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 32) R mem aw rdata σ k C)
    : RDrev fork LeanSphincs.leanSphincsBytecode g s0 := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 16) rfl).drop 9 32 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 35. -/
theorem leanSphincs_block_35_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 35) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 35) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 165) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 165) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_35_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 35) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_35_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 35. -/
theorem leanSphincs_block_35_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 35) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 41) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 35) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 165) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_35_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 35) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 41) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_35_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem leanSphincs_block_41_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 41) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) R mem aw rdata σ (k + 7) (C + ((27))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 4 41 rfl
  have r1 := r0.push1 (UInt256.ofNat 160) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.calldatasize d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 165) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 165) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_41_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 41) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_41_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem leanSphincs_block_41_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 41) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 83) R mem aw rdata σ (k + 7) (C + ((27))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 4 41 rfl
  have r1 := r0.push1 (UInt256.ofNat 160) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.calldatasize d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 165) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_41_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 41) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 83) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_41_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_83_taken`. -/
def leanSphincs_block_83_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 100).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 83. -/
theorem leanSphincs_block_83_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) (UInt256.ofNat 18446744073709551615)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 83) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (leanSphincs_block_83_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 15) (C + ((52))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 11 83 rfl
  have r1 := r0.push1 (UInt256.ofNat 132) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 100) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.calldataload d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 68) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.calldataload d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 36) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.calldataload d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d10.head (by evm_ov)
  have d11 := d10.next (Nat.succ 8) rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.gt d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 165) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiT d14.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 165) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_83_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) (UInt256.ofNat 18446744073709551615)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 83) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (leanSphincs_block_83_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_83_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_83_fallthrough`. -/
def leanSphincs_block_83_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 100).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 83. -/
theorem leanSphincs_block_83_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) (UInt256.ofNat 18446744073709551615)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 83) R mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 113) (leanSphincs_block_83_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 15) (C + ((52))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 11 83 rfl
  have r1 := r0.push1 (UInt256.ofNat 132) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 100) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.calldataload d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 68) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.calldataload d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 36) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.calldataload d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d10.head (by evm_ov)
  have d11 := d10.next (Nat.succ 8) rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.gt d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 165) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiNT d14.head hcond (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_83_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) (UInt256.ofNat 18446744073709551615)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 83) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 113) (leanSphincs_block_83_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_83_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 113. -/
theorem leanSphincs_block_113_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (x4 + (UInt256.ofNat 35)) (UInt256.ofNat ee.calldata.size))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 113) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ (k + 8) (C + ((30))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 26 113 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 35) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup7 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 165) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 165) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_113_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (x4 + (UInt256.ofNat 35)) (UInt256.ofNat ee.calldata.size))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 113) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_113_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 113. -/
theorem leanSphincs_block_113_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (x4 + (UInt256.ofNat 35)) (UInt256.ofNat ee.calldata.size))) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 113) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 124) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ (k + 8) (C + ((30))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 26 113 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 35) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup7 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 165) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_113_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (x4 + (UInt256.ofNat 35)) (UInt256.ofNat ee.calldata.size))) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 113) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 124) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_113_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_124_taken`. -/
def leanSphincs_block_124_taken_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x0 :: x1 :: x2 :: x3 :: (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 124. -/
theorem leanSphincs_block_124_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) (UInt256.ofNat 18446744073709551615)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 124) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (leanSphincs_block_124_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 10) (C + ((37))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 34 124 rfl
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
  have r10 := r9.jumpiT d9.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 165) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_124_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) (UInt256.ofNat 18446744073709551615)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 124) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (leanSphincs_block_124_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_124_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_124_fallthrough`. -/
def leanSphincs_block_124_fallthrough_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x0 :: x1 :: x2 :: x3 :: (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 124. -/
theorem leanSphincs_block_124_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) (UInt256.ofNat 18446744073709551615)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 124) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 145) (leanSphincs_block_124_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 10) (C + ((37))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 34 124 rfl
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
theorem leanSphincs_block_124_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x4).toNat 32)) (UInt256.ofNat 18446744073709551615)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 124) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 145) (leanSphincs_block_124_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_124_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 145. -/
theorem leanSphincs_block_145_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 145) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 44 145 rfl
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
  have r9 := r8.jumpiT d8.head hcond (LeanSphincs.Bytecode.jumpdest_code (t := 165) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_145_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 145) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_145_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 145. -/
theorem leanSphincs_block_145_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 145) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 157) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 44 145 rfl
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
theorem leanSphincs_block_145_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.gt ((x0 + x5) + (UInt256.ofNat 36)) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 145) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 157) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_145_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_157`. -/
def leanSphincs_block_157_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x1 :: x2 :: x3 :: ((UInt256.ofNat 36) + x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 157. -/
theorem leanSphincs_block_157 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 157) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 10469) (leanSphincs_block_157_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 5) (C + ((20))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 35) rfl).drop 53 157 rfl
  have r1 := r0.push1 (UInt256.ofNat 36) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 10469) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (LeanSphincs.Bytecode.jumpdest_code (t := 10469) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_157_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 157) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 10469) (leanSphincs_block_157_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_157 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 165. -/
theorem leanSphincs_block_165 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 165) R mem aw rdata σ k C)
    : RDrev fork LeanSphincs.leanSphincsBytecode g s0 := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 165) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

end leanSphincsBlocks
