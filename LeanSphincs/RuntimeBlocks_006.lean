import Reasoning.Reach
import LeanSphincs.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `leanSphincs_block_7856`. -/
def leanSphincs_block_7856_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 76)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 346)).toNat 32)) :: (UInt256.ofNat 7914) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7856`. -/
def leanSphincs_block_7856_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8593944123082061379093159043613555660984881674403010612303492563087302590464).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 460).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7856. -/
theorem leanSphincs_block_7856 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7856) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7856_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7856_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 460) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 460) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 460) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7856) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7856_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7856) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7856_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7856_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7856 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7914`. -/
def leanSphincs_block_7914_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 80)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 364)).toNat 32)) :: (UInt256.ofNat 7972) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7914`. -/
def leanSphincs_block_7914_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9046256971665327767466483203803742801036717552003169065582623750618213253120).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 478).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7914. -/
theorem leanSphincs_block_7914 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7914) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7914_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7914_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7914) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7914_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7914) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7914_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7914_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7914 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7972`. -/
def leanSphincs_block_7972_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 84)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 382)).toNat 32)) :: (UInt256.ofNat 8030) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7972`. -/
def leanSphincs_block_7972_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9498569820248594155839807363993929941088553429603327518861754938149123915776).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 496).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7972. -/
theorem leanSphincs_block_7972 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7972) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7972_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7972_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 496) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 496) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 496) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7972) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7972_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7972) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7972_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7972_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7972 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8030`. -/
def leanSphincs_block_8030_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 88)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 400)).toNat 32)) :: (UInt256.ofNat 8088) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8030`. -/
def leanSphincs_block_8030_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 9950882668831860544213131524184117081140389307203485972140886125680034578432).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 514).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8030. -/
theorem leanSphincs_block_8030 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8030) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8030_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8030_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 514) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 514) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 514) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8030) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8030_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8030) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8030_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8030_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8030 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8088`. -/
def leanSphincs_block_8088_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 92)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 418)).toNat 32)) :: (UInt256.ofNat 8146) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8088`. -/
def leanSphincs_block_8088_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 10403195517415126932586455684374304221192225184803644425420017313210945241088).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 532).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8088. -/
theorem leanSphincs_block_8088 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8088) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8088_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8088_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 532) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 532) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 532) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8088) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8088_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8088) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8088_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8088_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8088 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8146`. -/
def leanSphincs_block_8146_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 96)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 436)).toNat 32)) :: (UInt256.ofNat 8204) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8146`. -/
def leanSphincs_block_8146_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 10855508365998393320959779844564491361244061062403802878699148500741855903744).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 550).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8146. -/
theorem leanSphincs_block_8146 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8146) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8146_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8146_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 550) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 550) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 550) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8146) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8146_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8146) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8146_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8146_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8146 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8204`. -/
def leanSphincs_block_8204_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 100)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 454)).toNat 32)) :: (UInt256.ofNat 8262) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8204`. -/
def leanSphincs_block_8204_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 11307821214581659709333104004754678501295896940003961331978279688272766566400).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 568).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8204. -/
theorem leanSphincs_block_8204 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8204) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8204_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8204_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 568) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 568) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 568) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8204) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8204_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8204) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8204_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8204_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8204 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8262`. -/
def leanSphincs_block_8262_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 104)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 472)).toNat 32)) :: (UInt256.ofNat 8320) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8262`. -/
def leanSphincs_block_8262_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 11760134063164926097706428164944865641347732817604119785257410875803677229056).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 586).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8262. -/
theorem leanSphincs_block_8262 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8262) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8262_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8262_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 586) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 586) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 586) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8262) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8262_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8262) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8262_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8262_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8262 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8320`. -/
def leanSphincs_block_8320_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 108)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 490)).toNat 32)) :: (UInt256.ofNat 8378) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8320`. -/
def leanSphincs_block_8320_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 12212446911748192486079752325135052781399568695204278238536542063334587891712).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 604).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8320. -/
theorem leanSphincs_block_8320 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8320) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8320_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8320_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 604) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 604) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 604) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8320) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8320_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8320) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8320_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8320_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8320 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8378`. -/
def leanSphincs_block_8378_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 112)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 508)).toNat 32)) :: (UInt256.ofNat 8436) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8378`. -/
def leanSphincs_block_8378_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 12664759760331458874453076485325239921451404572804436691815673250865498554368).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 622).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8378. -/
theorem leanSphincs_block_8378 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8378) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8378_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8378_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 622) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 622) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 622) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8378) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8378_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8378) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8378_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8378_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8378 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8436`. -/
def leanSphincs_block_8436_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 116)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 526)).toNat 32)) :: (UInt256.ofNat 8494) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8436`. -/
def leanSphincs_block_8436_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 13117072608914725262826400645515427061503240450404595145094804438396409217024).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 640).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8436. -/
theorem leanSphincs_block_8436 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8436) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8436_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8436_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 640) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8436) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8436_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8436) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8436_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8436_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8436 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8494`. -/
def leanSphincs_block_8494_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 120)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 544)).toNat 32)) :: (UInt256.ofNat 8552) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8494`. -/
def leanSphincs_block_8494_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 13569385457497991651199724805705614201555076328004753598373935625927319879680).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 658).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8494. -/
theorem leanSphincs_block_8494 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8494) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8494_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8494_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 658) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8494) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8494_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8494) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8494_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8494_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8494 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8552`. -/
def leanSphincs_block_8552_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 124)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 562)).toNat 32)) :: (UInt256.ofNat 8610) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8552`. -/
def leanSphincs_block_8552_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14021698306081258039573048965895801341606912205604912051653066813458230542336).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 676).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8552. -/
theorem leanSphincs_block_8552 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8552) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8552_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8552_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 676) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 676) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 676) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8552) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8552_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8552) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8552_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8552_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8552 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8610`. -/
def leanSphincs_block_8610_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 128)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 580)).toNat 32)) :: (UInt256.ofNat 8668) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8610`. -/
def leanSphincs_block_8610_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14474011154664524427946373126085988481658748083205070504932198000989141204992).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 694).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8610. -/
theorem leanSphincs_block_8610 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8610) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8610_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8610_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 694) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 694) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 694) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8610) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8610_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8610) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8610_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8610_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8610 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8668`. -/
def leanSphincs_block_8668_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 132)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 598)).toNat 32)) :: (UInt256.ofNat 8726) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8668`. -/
def leanSphincs_block_8668_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 14926324003247790816319697286276175621710583960805228958211329188520051867648).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 712).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8668. -/
theorem leanSphincs_block_8668 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8668) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8668_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8668_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 712) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 712) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 712) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8668) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8668_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8668) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8668_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8668_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8668 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8726`. -/
def leanSphincs_block_8726_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 136)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 616)).toNat 32)) :: (UInt256.ofNat 8784) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8726`. -/
def leanSphincs_block_8726_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 15378636851831057204693021446466362761762419838405387411490460376050962530304).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 730).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8726. -/
theorem leanSphincs_block_8726 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8726) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8726_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8726_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 730) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 730) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 730) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8726) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8726_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8726) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8726_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8726_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8726 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8784`. -/
def leanSphincs_block_8784_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 140)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + x2).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8784`. -/
def leanSphincs_block_8784_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 15830949700414323593066345606656549901814255716005545864769591563581873192960).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 748).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8784. -/
theorem leanSphincs_block_8784 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8784) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8784_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8784_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 748) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (UInt256.ofNat 748) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 748) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8784) rfl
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
  have r13 := r12.jump d12.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8784_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8784) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_8784_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8784_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8784 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_8835`. -/
def leanSphincs_block_8835_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 96) (UInt256.ofNat 688) (x0.toByteArray.write 0 mem (UInt256.ofNat 766).toNat 32)) :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8835`. -/
def leanSphincs_block_8835_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 766).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8835. -/
theorem leanSphincs_block_8835 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsBytecode 0).contains x1 = true)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8835) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 x1 (leanSphincs_block_8835_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincs_block_8835_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 766) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 688)) rdata σ (k + 8) (C + ((24) + (memExpansionCost aw (UInt256.ofNat 766) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 766) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 688)) + (30 + 6 * (((UInt256.ofNat 688).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8835) rfl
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
  have r8 := r7.jump d7.head hvalid (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_8835_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsBytecode 0).contains x1 = true)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8835) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 x1 (leanSphincs_block_8835_stack (mem := mem) (x0 := x0) (R := R)) (leanSphincs_block_8835_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8835 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 8848. -/
theorem leanSphincs_block_8848 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8848) R mem aw rdata σ k C)
    : RDret fork LeanSphincs.leanSphincsBytecode g s0 σ (((⟨0⟩ : UInt256).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8848) rfl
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

/-- Final stack for bytecode block summary `leanSphincs_block_8856`. -/
def leanSphincs_block_8856_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 18)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)) :: (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 2)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) :: (UInt256.ofNat 18) :: x2 :: (UInt256.ofNat 18) :: x1 :: x3 :: (UInt256.ofNat 21474836480) :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_8856`. -/
def leanSphincs_block_8856_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 2))) (UInt256.ofNat 8589934592)).toByteArray.write 0 (ee.calldata.write (x2 + (UInt256.ofNat 18)).toNat ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)).toByteArray.write 0 ((UInt256.lor (UInt256.lor x3 (UInt256.shiftRight x1 (UInt256.ofNat 1))) (UInt256.ofNat 4294967296)).toByteArray.write 0 (ee.calldata.write x2.toNat (x0.toByteArray.write 0 mem (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)).toNat 32) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))).toNat (UInt256.ofNat 18).toNat) (UInt256.ofNat 8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8856. -/
theorem leanSphincs_block_8856 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8856) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 9042) (leanSphincs_block_8856_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8856_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 64) (C + ((176) + (memExpansionCost aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land x1 (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248)) (⟨32⟩ : UInt256)) (UInt256.sub (UInt256.ofNat 98) (UInt256.byteAt (UInt256.land (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 1)) (UInt256.ofNat 18194991073087801826048797662650574875991429170025124030736300660911398453248))) (UInt256.ofNat 18)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 8856) rfl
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
theorem leanSphincs_block_8856_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 8856) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 9042) (leanSphincs_block_8856_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_8856_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_8856 hstack h)
  exact ⟨_, k', C', h'⟩

end leanSphincsBlocks
