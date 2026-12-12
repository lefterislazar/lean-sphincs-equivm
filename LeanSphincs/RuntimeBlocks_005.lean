import Reasoning.Reach
import LeanSphincs.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `leanSphincs_block_6641_fallthrough`. -/
def leanSphincs_block_6641_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) :: x1 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6641_fallthrough`. -/
def leanSphincs_block_6641_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (x2.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 79228162514264337593543950336)).toByteArray.write 0 (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat) (UInt256.ofNat 106).toNat 32) (UInt256.ofNat 10).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6641. -/
theorem leanSphincs_block_6641_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land (UInt256.shiftRight (UInt256.mul ((UInt256.land ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 96)) (UInt256.ofNat 85970684548876642247275578395075471744466620175)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 100)) (UInt256.ofNat 85970684548876642247275578395075471744466620175))) (UInt256.ofNat 5686776798952929642815894290724836652357714175)) + (UInt256.land (UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 96)) (UInt256.ofNat 85970684548876642247275578395075471744466620175)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 100)) (UInt256.ofNat 85970684548876642247275578395075471744466620175))) (UInt256.ofNat 8)) (UInt256.ofNat 5686776798952929642815894290724836652357714175))) (UInt256.ofNat 22301085486089920167905467806764065303363585)) (UInt256.ofNat 144)) (UInt256.ofNat 65535)) (UInt256.ofNat 375)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6816) (leanSphincs_block_6641_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincs_block_6641_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 62) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 66)) (UInt256.ofNat 106) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)) rdata σ (k + 54) (C + ((162) + (memExpansionCost aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 62) (UInt256.ofNat 4)) + (3 + 3 * (((UInt256.ofNat 4).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 62) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 66)) + (30 + 6 * (((UInt256.ofNat 66).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 62) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 66)) (UInt256.ofNat 106) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 10) (⟨32⟩ : UInt256)) (UInt256.ofNat 42) (⟨32⟩ : UInt256)) (UInt256.ofNat 62) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 66)) (UInt256.ofNat 106) (⟨32⟩ : UInt256)) (UInt256.ofNat 10) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 6641) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 554597137599850363154807652352) (width := 13) (op := .PUSH13) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 13) rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.or d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 10) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 42) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 4) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 62) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genCalldatacopy r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 66) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push0 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genKeccak256 r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 13) rfl
  have r19 := r18.dup2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 106) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 10) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 375) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.push2 (UInt256.ofNat 65535) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.pushConst (UInt256.ofNat 22301085486089920167905467806764065303363585) (width := 19) (op := .PUSH19) (by decide) d26.head (by evm_ov)
  have d27 := d26.next (Nat.succ 19) rfl
  have r28 := r27.push20 (UInt256.ofNat 85970684548876642247275578395075471744466620175) d27.head (by evm_ov)
  have d28 := d27.next 21 rfl
  have r29 := r28.dup5 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 100) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.shr d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.and d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push20 (UInt256.ofNat 85970684548876642247275578395075471744466620175) d32.head (by evm_ov)
  have d33 := d32.next 21 rfl
  have r34 := r33.dup6 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 96) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.shr d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.and d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.add d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.pushConst (UInt256.ofNat 5686776798952929642815894290724836652357714175) (width := 19) (op := .PUSH19) (by decide) d38.head (by evm_ov)
  have d39 := d38.next (Nat.succ 19) rfl
  have r40 := r39.dup1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup3 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 8) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.shr d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.and d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap2 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.and d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.add d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.mul d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 144) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.shr d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.and d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 9090) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.jumpiNT d53.head hcond (by evm_ov)
  exact RD.normalizeCounters r54 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_6641_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land (UInt256.shiftRight (UInt256.mul ((UInt256.land ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 96)) (UInt256.ofNat 85970684548876642247275578395075471744466620175)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 100)) (UInt256.ofNat 85970684548876642247275578395075471744466620175))) (UInt256.ofNat 5686776798952929642815894290724836652357714175)) + (UInt256.land (UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 96)) (UInt256.ofNat 85970684548876642247275578395075471744466620175)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 66) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 10).toNat 32) (UInt256.ofNat 42).toNat 32) (UInt256.ofNat 62).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 100)) (UInt256.ofNat 85970684548876642247275578395075471744466620175))) (UInt256.ofNat 8)) (UInt256.ofNat 5686776798952929642815894290724836652357714175))) (UInt256.ofNat 22301085486089920167905467806764065303363585)) (UInt256.ofNat 144)) (UInt256.ofNat 65535)) (UInt256.ofNat 375)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6816) (leanSphincs_block_6641_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincs_block_6641_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6641_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6816`. -/
def leanSphincs_block_6816_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.ofNat 6840) :: x1 :: (UInt256.ofNat 784) :: x0 :: (UInt256.ofNat 9077) :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6816`. -/
def leanSphincs_block_6816_memory {mem : ByteArray} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 mem (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6816. -/
theorem leanSphincs_block_6816 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6816) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6816_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) (leanSphincs_block_6816_memory (mem := mem)) (M aw (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 14) (C + ((46) + (memExpansionCost aw (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 6641) rfl).drop 54 6816 rfl
  have r1 := r0.push2 (UInt256.ofNat 784) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 9077) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 6840) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 4) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 885) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_6816_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6816) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6816_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) (leanSphincs_block_6816_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6816 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6840`. -/
def leanSphincs_block_6840_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 4)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 24)).toNat 32)) :: (UInt256.ofNat 6896) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6840`. -/
def leanSphincs_block_6840_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 452312848583266388373324160190187140051835877600158453279131187530910662656).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 138).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6840. -/
theorem leanSphincs_block_6840 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6840) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6840_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6840_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 138) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 138) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 138) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 6840) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 138) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 452312848583266388373324160190187140051835877600158453279131187530910662656) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 6896) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 24) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 4) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_6840_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6840) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6840_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6840_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6840 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6896`. -/
def leanSphincs_block_6896_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 8)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 44)).toNat 32)) :: (UInt256.ofNat 6952) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6896`. -/
def leanSphincs_block_6896_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 904625697166532776746648320380374280103671755200316906558262375061821325312).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 158).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6896. -/
theorem leanSphincs_block_6896 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6896) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6896_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6896_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 158) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 158) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 158) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 6896) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 158) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 904625697166532776746648320380374280103671755200316906558262375061821325312) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 6952) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 44) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 8) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_6896_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6896) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6896_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6896_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6896 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6952`. -/
def leanSphincs_block_6952_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 12)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 64)).toNat 32)) :: (UInt256.ofNat 7008) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6952`. -/
def leanSphincs_block_6952_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1356938545749799165119972480570561420155507632800475359837393562592731987968).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 178).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6952. -/
theorem leanSphincs_block_6952 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6952) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6952_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6952_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 178) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 178) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 178) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 6952) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 178) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 1356938545749799165119972480570561420155507632800475359837393562592731987968) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7008) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 12) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_6952_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6952) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6952_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6952_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6952 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7008`. -/
def leanSphincs_block_7008_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 16)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 84)).toNat 32)) :: (UInt256.ofNat 7064) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7008`. -/
def leanSphincs_block_7008_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1809251394333065553493296640760748560207343510400633813116524750123642650624).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 198).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7008. -/
theorem leanSphincs_block_7008 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7008) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7008_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7008_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 198) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 198) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 198) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7008) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 198) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 1809251394333065553493296640760748560207343510400633813116524750123642650624) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7064) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 84) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 16) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7008_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7008) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7008_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7008_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7008 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7064`. -/
def leanSphincs_block_7064_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 20)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 104)).toNat 32)) :: (UInt256.ofNat 7120) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7064`. -/
def leanSphincs_block_7064_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 2261564242916331941866620800950935700259179388000792266395655937654553313280).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 218).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7064. -/
theorem leanSphincs_block_7064 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7064) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7064_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7064_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 218) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 218) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 218) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7064) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 218) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2261564242916331941866620800950935700259179388000792266395655937654553313280) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7120) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 104) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 20) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7064_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7064) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7064_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7064_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7064 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7120`. -/
def leanSphincs_block_7120_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 24)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 124)).toNat 32)) :: (UInt256.ofNat 7176) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7120`. -/
def leanSphincs_block_7120_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 2713877091499598330239944961141122840311015265600950719674787125185463975936).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 238).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7120. -/
theorem leanSphincs_block_7120 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7120) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7120_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7120_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 238) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 238) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 238) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7120) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 238) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2713877091499598330239944961141122840311015265600950719674787125185463975936) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7176) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 124) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 24) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7120_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7120) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7120_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7120_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7120 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7176`. -/
def leanSphincs_block_7176_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 28)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 144)).toNat 32)) :: (UInt256.ofNat 7233) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7176`. -/
def leanSphincs_block_7176_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 3166189940082864718613269121331309980362851143201109172953918312716374638592).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 258).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7176. -/
theorem leanSphincs_block_7176 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7176) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7176_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7176_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 258) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 258) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 258) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7176) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 258) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 3166189940082864718613269121331309980362851143201109172953918312716374638592) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7233) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 144) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 28) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7176_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7176) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7176_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7176_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7176 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7233`. -/
def leanSphincs_block_7233_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 164)).toNat 32)) :: (UInt256.ofNat 7290) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7233`. -/
def leanSphincs_block_7233_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 3618502788666131106986593281521497120414687020801267626233049500247285301248).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 278).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7233. -/
theorem leanSphincs_block_7233 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7233) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7233_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7233_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 278) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 278) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 278) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7233) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 278) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 3618502788666131106986593281521497120414687020801267626233049500247285301248) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7290) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 164) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 32) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7233_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7233) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7233_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7233_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7233 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7290`. -/
def leanSphincs_block_7290_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 36)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 184)).toNat 32)) :: (UInt256.ofNat 7347) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7290`. -/
def leanSphincs_block_7290_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 4070815637249397495359917441711684260466522898401426079512180687778195963904).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 298).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7290. -/
theorem leanSphincs_block_7290 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7290) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7290_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7290_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7290) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 298) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4070815637249397495359917441711684260466522898401426079512180687778195963904) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7347) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 184) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 36) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7290_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7290) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7290_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7290_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7290 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7347`. -/
def leanSphincs_block_7347_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 40)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 204)).toNat 32)) :: (UInt256.ofNat 7404) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7347`. -/
def leanSphincs_block_7347_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 4523128485832663883733241601901871400518358776001584532791311875309106626560).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 318).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7347. -/
theorem leanSphincs_block_7347 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7347) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7347_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7347_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 318) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 318) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 318) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7347) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 318) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4523128485832663883733241601901871400518358776001584532791311875309106626560) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7404) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 204) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 40) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7347_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7347) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7347_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7347_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7347 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7404`. -/
def leanSphincs_block_7404_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 44)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 224)).toNat 32)) :: (UInt256.ofNat 7461) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7404`. -/
def leanSphincs_block_7404_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 4975441334415930272106565762092058540570194653601742986070443062840017289216).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 338).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7404. -/
theorem leanSphincs_block_7404 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7404) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7404_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7404_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 338) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 338) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 338) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7404) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 338) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4975441334415930272106565762092058540570194653601742986070443062840017289216) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7461) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 224) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 44) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7404_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7404) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7404_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7404_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7404 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7461`. -/
def leanSphincs_block_7461_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 48)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 244)).toNat 32)) :: (UInt256.ofNat 7518) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7461`. -/
def leanSphincs_block_7461_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 5427754182999196660479889922282245680622030531201901439349574250370927951872).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 358).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7461. -/
theorem leanSphincs_block_7461 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7461) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7461_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7461_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 358) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 358) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 358) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7461) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 358) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 5427754182999196660479889922282245680622030531201901439349574250370927951872) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7518) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 244) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 48) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7461_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7461) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7461_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7461_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7461 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7518`. -/
def leanSphincs_block_7518_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 52)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 264)).toNat 32)) :: (UInt256.ofNat 7576) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7518`. -/
def leanSphincs_block_7518_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 5880067031582463048853214082472432820673866408802059892628705437901838614528).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 378).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7518. -/
theorem leanSphincs_block_7518 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7518) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7518_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7518_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 378) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 378) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 378) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7518) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 378) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 5880067031582463048853214082472432820673866408802059892628705437901838614528) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 37) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7576) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 264) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 52) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7518_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7518) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7518_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7518_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7518 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7576`. -/
def leanSphincs_block_7576_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 56)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 284)).toNat 32)) :: (UInt256.ofNat 7634) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7576`. -/
def leanSphincs_block_7576_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 398).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7576. -/
theorem leanSphincs_block_7576 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7576) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7576_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7576_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7576) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7576_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7576) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7576_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7576_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7576 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7634`. -/
def leanSphincs_block_7634_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 60)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 304)).toNat 32)) :: (UInt256.ofNat 7692) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7634`. -/
def leanSphincs_block_7634_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6784692728748995825599862402852807100777538164002376799186967812963659939840).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 418).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7634. -/
theorem leanSphincs_block_7634 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7634) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7634_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7634_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7634) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7634_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7634) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7634_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7634_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7634 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7692`. -/
def leanSphincs_block_7692_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 64)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 324)).toNat 32)) :: (UInt256.ofNat 7750) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7692`. -/
def leanSphincs_block_7692_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7237005577332262213973186563042994240829374041602535252466099000494570602496).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 438).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7692. -/
theorem leanSphincs_block_7692 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7692) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7692_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7692_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7692) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7692_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7692) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7692_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7692_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7692 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7750`. -/
def leanSphincs_block_7750_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 68)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 344)).toNat 32)) :: (UInt256.ofNat 7808) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7750`. -/
def leanSphincs_block_7750_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7689318425915528602346510723233181380881209919202693705745230188025481265152).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 458).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7750. -/
theorem leanSphincs_block_7750 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7750) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7750_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7750_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7750) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7750_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7750) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7750_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7750_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7750 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7808`. -/
def leanSphincs_block_7808_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 72)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 364)).toNat 32)) :: (UInt256.ofNat 7866) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7808`. -/
def leanSphincs_block_7808_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8141631274498794990719834883423368520933045796802852159024361375556391927808).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 478).toNat 32) (UInt256.ofNat 37).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7808. -/
theorem leanSphincs_block_7808 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7808) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7808_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7808_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 478) (⟨32⟩ : UInt256)) (UInt256.ofNat 37) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7808) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7808_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7808) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7808_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7808_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7808 hstack h)
  exact ⟨_, k', C', h'⟩

end leanSphincsBlocks
