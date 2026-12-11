import Reasoning.Reach
import LeanSphincs.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `leanSphincs_block_6641_fallthrough`. -/
def leanSphincs_block_6641_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) :: x1 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6641_fallthrough`. -/
def leanSphincs_block_6641_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (x2.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 79228162514264337593543950336)).toByteArray.write 0 (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat) (UInt256.ofNat 104).toNat 32) (UInt256.ofNat 8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6641. -/
theorem leanSphincs_block_6641_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land (UInt256.shiftRight (UInt256.mul ((UInt256.land ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 112)) (UInt256.ofNat 1311808541090036655384454016038138912116495)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 116)) (UInt256.ofNat 1311808541090036655384454016038138912116495))) (UInt256.ofNat 86773327620741724286131199504468332708095)) + (UInt256.land (UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 112)) (UInt256.ofNat 1311808541090036655384454016038138912116495)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 116)) (UInt256.ofNat 1311808541090036655384454016038138912116495))) (UInt256.ofNat 8)) (UInt256.ofNat 86773327620741724286131199504468332708095))) (UInt256.ofNat 340287559297026369749534115703797383169)) (UInt256.ofNat 128)) (UInt256.ofNat 65535)) (UInt256.ofNat 340)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6808) (leanSphincs_block_6641_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincs_block_6641_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 58) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.ofNat 104) (⟨32⟩ : UInt256)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)) rdata σ (k + 54) (C + ((162) + (memExpansionCost aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 58) (UInt256.ofNat 4)) + (3 + 3 * (((UInt256.ofNat 4).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 58) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) + (30 + 6 * (((UInt256.ofNat 62).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 58) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.ofNat 104) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 8) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 58) (UInt256.ofNat 4)) (⟨0⟩ : UInt256) (UInt256.ofNat 62)) (UInt256.ofNat 104) (⟨32⟩ : UInt256)) (UInt256.ofNat 8) (⟨32⟩ : UInt256)))) := by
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
  have r5 := r4.push1 (UInt256.ofNat 8) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 40) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 4) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 58) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genCalldatacopy r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 62) d13.head (by evm_ov)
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
  have r21 := r20.push1 (UInt256.ofNat 104) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 8) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 340) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.push2 (UInt256.ofNat 65535) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.pushConst (UInt256.ofNat 340287559297026369749534115703797383169) (width := 17) (op := .PUSH17) (by decide) d26.head (by evm_ov)
  have d27 := d26.next (Nat.succ 17) rfl
  have r28 := r27.pushConst (UInt256.ofNat 1311808541090036655384454016038138912116495) (width := 18) (op := .PUSH18) (by decide) d27.head (by evm_ov)
  have d28 := d27.next (Nat.succ 18) rfl
  have r29 := r28.dup5 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 116) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.shr d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.and d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.pushConst (UInt256.ofNat 1311808541090036655384454016038138912116495) (width := 18) (op := .PUSH18) (by decide) d32.head (by evm_ov)
  have d33 := d32.next (Nat.succ 18) rfl
  have r34 := r33.dup6 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 112) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.shr d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.and d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.add d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.pushConst (UInt256.ofNat 86773327620741724286131199504468332708095) (width := 17) (op := .PUSH17) (by decide) d38.head (by evm_ov)
  have d39 := d38.next (Nat.succ 17) rfl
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
  have r49 := r48.push1 (UInt256.ofNat 128) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.shr d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.and d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 8848) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.jumpiNT d53.head hcond (by evm_ov)
  exact RD.normalizeCounters r54 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_6641_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land (UInt256.shiftRight (UInt256.mul ((UInt256.land ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 112)) (UInt256.ofNat 1311808541090036655384454016038138912116495)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 116)) (UInt256.ofNat 1311808541090036655384454016038138912116495))) (UInt256.ofNat 86773327620741724286131199504468332708095)) + (UInt256.land (UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 112)) (UInt256.ofNat 1311808541090036655384454016038138912116495)) + (UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 62) (ee.calldata.write x1.toNat (x0.toByteArray.write 0 ((UInt256.lor x2 (UInt256.ofNat 554597137599850363154807652352)).toByteArray.write 0 mem (UInt256.ofNat 8).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 58).toNat (UInt256.ofNat 4).toNat)) (UInt256.ofNat 116)) (UInt256.ofNat 1311808541090036655384454016038138912116495))) (UInt256.ofNat 8)) (UInt256.ofNat 86773327620741724286131199504468332708095))) (UInt256.ofNat 340287559297026369749534115703797383169)) (UInt256.ofNat 128)) (UInt256.ofNat 65535)) (UInt256.ofNat 340)) = (UInt256.ofNat 0))
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6808) (leanSphincs_block_6641_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanSphincs_block_6641_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6641_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6808`. -/
def leanSphincs_block_6808_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.ofNat 6832) :: x1 :: (UInt256.ofNat 634) :: x0 :: (UInt256.ofNat 8835) :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6808`. -/
def leanSphincs_block_6808_memory {mem : ByteArray} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 mem (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6808. -/
theorem leanSphincs_block_6808 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6808) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6808_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) (leanSphincs_block_6808_memory (mem := mem)) (M aw (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 14) (C + ((46) + (memExpansionCost aw (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.Bytecode.decodes_code (t := 6641) rfl).drop 54 6808 rfl
  have r1 := r0.push2 (UInt256.ofNat 634) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 8835) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 6832) d6.head (by evm_ov)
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
theorem leanSphincs_block_6808_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6808) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6808_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) (leanSphincs_block_6808_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6808 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6832`. -/
def leanSphincs_block_6832_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 4)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 22)).toNat 32)) :: (UInt256.ofNat 6888) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6832`. -/
def leanSphincs_block_6832_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 452312848583266388373324160190187140051835877600158453279131187530910662656).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 136).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6832. -/
theorem leanSphincs_block_6832 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6832) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6832_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6832_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 136) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 136) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 136) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 6832) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 136) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 452312848583266388373324160190187140051835877600158453279131187530910662656) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 6888) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 22) d7.head (by evm_ov)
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
theorem leanSphincs_block_6832_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6832) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6832_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6832_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6832 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6888`. -/
def leanSphincs_block_6888_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 8)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 40)).toNat 32)) :: (UInt256.ofNat 6944) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6888`. -/
def leanSphincs_block_6888_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 904625697166532776746648320380374280103671755200316906558262375061821325312).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 154).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6888. -/
theorem leanSphincs_block_6888 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6888) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6888_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6888_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 154) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 154) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 154) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 6888) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 154) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 904625697166532776746648320380374280103671755200316906558262375061821325312) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 6944) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 40) d7.head (by evm_ov)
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
theorem leanSphincs_block_6888_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6888) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6888_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6888_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6888 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_6944`. -/
def leanSphincs_block_6944_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 12)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 58)).toNat 32)) :: (UInt256.ofNat 7000) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_6944`. -/
def leanSphincs_block_6944_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1356938545749799165119972480570561420155507632800475359837393562592731987968).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 172).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6944. -/
theorem leanSphincs_block_6944 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6944) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6944_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6944_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 172) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 172) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 172) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 6944) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 172) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 1356938545749799165119972480570561420155507632800475359837393562592731987968) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7000) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 58) d7.head (by evm_ov)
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
theorem leanSphincs_block_6944_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6944) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_6944_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_6944_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_6944 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7000`. -/
def leanSphincs_block_7000_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 16)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 76)).toNat 32)) :: (UInt256.ofNat 7056) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7000`. -/
def leanSphincs_block_7000_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1809251394333065553493296640760748560207343510400633813116524750123642650624).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 190).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7000. -/
theorem leanSphincs_block_7000 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7000) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7000_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7000_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 190) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 190) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 190) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7000) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 190) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 1809251394333065553493296640760748560207343510400633813116524750123642650624) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7056) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 76) d7.head (by evm_ov)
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
theorem leanSphincs_block_7000_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7000) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7000_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7000_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7000 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7056`. -/
def leanSphincs_block_7056_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 20)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 94)).toNat 32)) :: (UInt256.ofNat 7112) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7056`. -/
def leanSphincs_block_7056_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 2261564242916331941866620800950935700259179388000792266395655937654553313280).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 208).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7056. -/
theorem leanSphincs_block_7056 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7056) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7056_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7056_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 208) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 208) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 208) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7056) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 208) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2261564242916331941866620800950935700259179388000792266395655937654553313280) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7112) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 94) d7.head (by evm_ov)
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
theorem leanSphincs_block_7056_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7056) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7056_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7056_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7056 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7112`. -/
def leanSphincs_block_7112_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 24)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 112)).toNat 32)) :: (UInt256.ofNat 7168) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7112`. -/
def leanSphincs_block_7112_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 2713877091499598330239944961141122840311015265600950719674787125185463975936).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 226).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7112. -/
theorem leanSphincs_block_7112 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7112) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7112_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7112_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 226) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 226) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 226) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7112) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 226) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2713877091499598330239944961141122840311015265600950719674787125185463975936) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7168) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 112) d7.head (by evm_ov)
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
theorem leanSphincs_block_7112_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7112) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7112_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7112_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7112 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7168`. -/
def leanSphincs_block_7168_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 28)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 130)).toNat 32)) :: (UInt256.ofNat 7224) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7168`. -/
def leanSphincs_block_7168_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 3166189940082864718613269121331309980362851143201109172953918312716374638592).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 244).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7168. -/
theorem leanSphincs_block_7168 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7168) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7168_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7168_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 244) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 244) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 244) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7168) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 244) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 3166189940082864718613269121331309980362851143201109172953918312716374638592) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7224) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 130) d7.head (by evm_ov)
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
theorem leanSphincs_block_7168_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7168) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7168_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7168_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7168 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7224`. -/
def leanSphincs_block_7224_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 148)).toNat 32)) :: (UInt256.ofNat 7281) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7224`. -/
def leanSphincs_block_7224_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 3618502788666131106986593281521497120414687020801267626233049500247285301248).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 262).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7224. -/
theorem leanSphincs_block_7224 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7224) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7224_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7224_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 262) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 262) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 262) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7224) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 262) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 3618502788666131106986593281521497120414687020801267626233049500247285301248) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7281) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 148) d7.head (by evm_ov)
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
theorem leanSphincs_block_7224_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7224) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7224_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7224_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7224 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7281`. -/
def leanSphincs_block_7281_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 36)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 166)).toNat 32)) :: (UInt256.ofNat 7338) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7281`. -/
def leanSphincs_block_7281_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 4070815637249397495359917441711684260466522898401426079512180687778195963904).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 280).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7281. -/
theorem leanSphincs_block_7281 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7281) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7281_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7281_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 280) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 280) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 280) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7281) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 280) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4070815637249397495359917441711684260466522898401426079512180687778195963904) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7338) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 166) d7.head (by evm_ov)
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
theorem leanSphincs_block_7281_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7281) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7281_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7281_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7281 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7338`. -/
def leanSphincs_block_7338_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 40)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 184)).toNat 32)) :: (UInt256.ofNat 7395) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7338`. -/
def leanSphincs_block_7338_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 4523128485832663883733241601901871400518358776001584532791311875309106626560).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 298).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7338. -/
theorem leanSphincs_block_7338 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7338) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7338_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7338_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7338) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 298) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4523128485832663883733241601901871400518358776001584532791311875309106626560) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7395) d6.head (by evm_ov)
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
  have r13 := r12.push1 (UInt256.ofNat 40) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 885) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7338_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7338) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7338_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7338_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7338 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7395`. -/
def leanSphincs_block_7395_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 44)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 202)).toNat 32)) :: (UInt256.ofNat 7452) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7395`. -/
def leanSphincs_block_7395_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 4975441334415930272106565762092058540570194653601742986070443062840017289216).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 316).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7395. -/
theorem leanSphincs_block_7395 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7395) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7395_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7395_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 316) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 316) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 316) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7395) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 316) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4975441334415930272106565762092058540570194653601742986070443062840017289216) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7452) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 202) d7.head (by evm_ov)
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
theorem leanSphincs_block_7395_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7395) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7395_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7395_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7395 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7452`. -/
def leanSphincs_block_7452_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 48)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 220)).toNat 32)) :: (UInt256.ofNat 7509) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7452`. -/
def leanSphincs_block_7452_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 5427754182999196660479889922282245680622030531201901439349574250370927951872).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 334).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7452. -/
theorem leanSphincs_block_7452 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7452) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7452_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7452_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 334) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 334) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 334) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7452) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 334) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 5427754182999196660479889922282245680622030531201901439349574250370927951872) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7509) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 220) d7.head (by evm_ov)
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
theorem leanSphincs_block_7452_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7452) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7452_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7452_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7452 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7509`. -/
def leanSphincs_block_7509_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 52)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 238)).toNat 32)) :: (UInt256.ofNat 7566) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7509`. -/
def leanSphincs_block_7509_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 5880067031582463048853214082472432820673866408802059892628705437901838614528).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 352).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7509. -/
theorem leanSphincs_block_7509 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7509) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7509_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7509_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 352) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7509) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 352) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 5880067031582463048853214082472432820673866408802059892628705437901838614528) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7566) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 238) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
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
theorem leanSphincs_block_7509_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7509) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7509_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7509_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7509 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7566`. -/
def leanSphincs_block_7566_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 56)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 256)).toNat 32)) :: (UInt256.ofNat 7624) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7566`. -/
def leanSphincs_block_7566_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6332379880165729437226538242662619960725702286402218345907836625432749277184).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 370).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7566. -/
theorem leanSphincs_block_7566 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7566) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7566_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7566_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 370) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 370) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 370) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7566) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7566_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7566) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7566_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7566_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7566 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7624`. -/
def leanSphincs_block_7624_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 60)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 274)).toNat 32)) :: (UInt256.ofNat 7682) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7624`. -/
def leanSphincs_block_7624_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 6784692728748995825599862402852807100777538164002376799186967812963659939840).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 388).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7624. -/
theorem leanSphincs_block_7624 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7624) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7624_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7624_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 388) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 388) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 388) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7624) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7624_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7624) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7624_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7624_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7624 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7682`. -/
def leanSphincs_block_7682_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 64)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 292)).toNat 32)) :: (UInt256.ofNat 7740) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7682`. -/
def leanSphincs_block_7682_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7237005577332262213973186563042994240829374041602535252466099000494570602496).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 406).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7682. -/
theorem leanSphincs_block_7682 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7682) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7682_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7682_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 406) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 406) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 406) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7682) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7682_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7682) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7682_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7682_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7682 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7740`. -/
def leanSphincs_block_7740_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 68)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 310)).toNat 32)) :: (UInt256.ofNat 7798) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7740`. -/
def leanSphincs_block_7740_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7689318425915528602346510723233181380881209919202693705745230188025481265152).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 424).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7740. -/
theorem leanSphincs_block_7740 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7740) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7740_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7740_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 424) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 424) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 424) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7740) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7740_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7740) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7740_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7740_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7740 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_7798`. -/
def leanSphincs_block_7798_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftLeft x3 (UInt256.ofNat 72)) :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 328)).toNat 32)) :: (UInt256.ofNat 7856) :: x1 :: x2 :: x3 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_7798`. -/
def leanSphincs_block_7798_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8141631274498794990719834883423368520933045796802852159024361375556391927808).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 442).toNat 32) (UInt256.ofNat 35).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7798. -/
theorem leanSphincs_block_7798 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7798) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7798_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7798_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 442) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 442) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 442) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 7798) rfl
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
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 885) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_7798_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 7798) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 885) (leanSphincs_block_7798_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (leanSphincs_block_7798_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_7798 hstack h)
  exact ⟨_, k', C', h'⟩

end leanSphincsBlocks
