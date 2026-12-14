import Reasoning.Reach
import Reasoning.Initcode
import LeanSphincs.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanSphincs.leanSphincsCreationBytecode

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10881_taken`. -/
def leanSphincsCreation_block_10881_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x0 :: x4 :: x1 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 10881. -/
theorem leanSphincsCreation_block_10881_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 6772) x5) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 9090) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10881) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9090) (leanSphincsCreation_block_10881_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 10) (C + ((35))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 10881) rfl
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
  have r7 := r6.push2 (UInt256.ofNat 6772) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 9090) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (j tail (UInt256.ofNat 9090) hvalid) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10881_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 6772) x5) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 9090) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10881) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9090) (leanSphincsCreation_block_10881_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10881_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10881_fallthrough`. -/
def leanSphincsCreation_block_10881_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x0 :: x4 :: x1 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 10881. -/
theorem leanSphincsCreation_block_10881_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 6772) x5) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10881) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10895) (leanSphincsCreation_block_10881_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 10) (C + ((35))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 10881) rfl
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
  have r7 := r6.push2 (UInt256.ofNat 6772) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 9090) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10881_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.ofNat 6772) x5) = (UInt256.ofNat 0))
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10881) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10895) (leanSphincsCreation_block_10881_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10881_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_10895`. -/
def leanSphincsCreation_block_10895_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.lor (UInt256.land (UInt256.shiftLeft x1 (UInt256.ofNat 80)) (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)) (UInt256.land (UInt256.shiftLeft (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 120) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32)) (UInt256.ofNat 56)) (UInt256.ofNat 680564713559467323275078790916285136896))) (UInt256.land (UInt256.shiftLeft (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 120) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32)) (UInt256.ofNat 24)) (UInt256.ofNat 571849066284996100096))) :: (UInt256.ofNat 316912650057057350374175801344) :: x2 :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 120) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32)) :: (UInt256.ofNat 11604) :: (UInt256.lor (UInt256.lor (UInt256.land (UInt256.shiftLeft x1 (UInt256.ofNat 80)) (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)) (UInt256.land (UInt256.shiftLeft (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 120) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32)) (UInt256.ofNat 56)) (UInt256.ofNat 680564713559467323275078790916285136896))) (UInt256.land (UInt256.shiftLeft (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 120) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32)) (UInt256.ofNat 24)) (UInt256.ofNat 571849066284996100096))) :: (UInt256.ofNat 11625) :: (UInt256.ofNat 158456325028528675187087900672) :: (UInt256.lor (UInt256.land (UInt256.shiftLeft x1 (UInt256.ofNat 80)) (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)) (UInt256.land (UInt256.shiftLeft (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 120) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32)) (UInt256.ofNat 56)) (UInt256.ofNat 680564713559467323275078790916285136896))) :: (UInt256.ofNat 11647) :: (UInt256.ofNat 11773) :: (UInt256.ofNat 11828) :: (UInt256.ofNat 748288838313422294120445090675765434739024549904384) :: (UInt256.ofNat 6372) :: (UInt256.ofNat 1048575) :: (UInt256.land (UInt256.shiftLeft x1 (UInt256.ofNat 80)) (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 120) (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32)) :: x2 :: (UInt256.ofNat 11843) :: x1 :: (UInt256.ofNat 115792089237316195423570985008687907853269984665561335876943319670319585689600) :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_10895`. -/
def leanSphincsCreation_block_10895_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 (x1.toByteArray.write 0 (x4.toByteArray.write 0 (x0.toByteArray.write 0 ((UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936).toByteArray.write 0 (x3.toByteArray.write 0 (x1.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes x2.toNat 32)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 20).toNat 32) (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 60).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 96).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10895. -/
theorem leanSphincsCreation_block_10895 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 23 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10895) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11155) (leanSphincsCreation_block_10895_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_10895_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 60) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 120)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((186) + (memExpansionCost aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 60) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 60) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 60) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 60) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 120)) + (30 + 6 * (((UInt256.ofNat 120).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 60) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 120)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 20) (⟨32⟩ : UInt256)) (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 60) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 120)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 10881) rfl).drop 10 10895 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 11843) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665561335876943319670319585689600) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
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
  have r10 := r9.push1 (UInt256.ofNat 20) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 40) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 32551368986755228010810328642816140095867579606813225045500189901309607936) (width := 31) (op := .PUSH31) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 31) rfl
  have r16 := r15.push1 (UInt256.ofNat 60) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 80) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup6 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 112) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 120) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.push0 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genKeccak256 r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup4 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push0 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.pushConst (UInt256.ofNat 115792089237316195423570889227716603735216337268951367145133607836717993164800) (width := 32) (op := .PUSH32) (by decide) d28.head (by evm_ov)
  have d29 := d28.next (Nat.succ 32) rfl
  have r30 := r29.dup5 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 80) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.shl d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.and d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pushConst (UInt256.ofNat 1048575) (width := 3) (op := .PUSH3) (by decide) d33.head (by evm_ov)
  have d34 := d33.next (Nat.succ 3) rfl
  have r35 := r34.push2 (UInt256.ofNat 6372) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.pushConst (UInt256.ofNat 748288838313422294120445090675765434739024549904384) (width := 22) (op := .PUSH22) (by decide) d35.head (by evm_ov)
  have d36 := d35.next (Nat.succ 22) rfl
  have r37 := r36.push2 (UInt256.ofNat 11828) d36.head (by evm_ov)
  have d37 := d36.next 3 rfl
  have r38 := r37.push2 (UInt256.ofNat 11773) d37.head (by evm_ov)
  have d38 := d37.next 3 rfl
  have r39 := r38.push2 (UInt256.ofNat 11647) d38.head (by evm_ov)
  have d39 := d38.next 3 rfl
  have r40 := r39.pushConst (UInt256.ofNat 680564713559467323275078790916285136896) (width := 17) (op := .PUSH17) (by decide) d39.head (by evm_ov)
  have d40 := d39.next (Nat.succ 17) rfl
  have r41 := r40.dup9 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 56) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.shl d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.and d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup8 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.or d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup12 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 96) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.pushConst (UInt256.ofNat 158456325028528675187087900672) (width := 13) (op := .PUSH13) (by decide) d49.head (by evm_ov)
  have d50 := d49.next (Nat.succ 13) rfl
  have r51 := r50.push2 (UInt256.ofNat 11625) d50.head (by evm_ov)
  have d51 := d50.next 3 rfl
  have r52 := r51.dup12 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 11604) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.dup13 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.pushConst (UInt256.ofNat 571849066284996100096) (width := 9) (op := .PUSH9) (by decide) d54.head (by evm_ov)
  have d55 := d54.next (Nat.succ 9) rfl
  have r56 := r55.dup2 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 24) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.shl d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.and d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.dup7 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.or d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap3 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.pushConst (UInt256.ofNat 316912650057057350374175801344) (width := 13) (op := .PUSH13) (by decide) d62.head (by evm_ov)
  have d63 := d62.next (Nat.succ 13) rfl
  have r64 := r63.dup5 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_10895_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 23 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10895) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11155) (leanSphincsCreation_block_10895_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanSphincsCreation_block_10895_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_10895 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11155`. -/
def leanSphincsCreation_block_11155_stack {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x3 (UInt256.ofNat 246)) :: (UInt256.lor x5 (UInt256.ofNat 237684487542793012780631851008)) :: (x2 + (UInt256.ofNat 20)) :: (UInt256.ofNat 11172) :: x2 :: (UInt256.ofNat 3540) :: (UInt256.ofNat 1023) :: (UInt256.lor x5 (UInt256.ofNat 237684487542793012780631851008)) :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11155`. -/
def leanSphincsCreation_block_11155_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((UInt256.lor x0 x1).toByteArray.write 0 mem (UInt256.ofNat 106).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11155. -/
theorem leanSphincsCreation_block_11155 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11155) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11155_stack (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11155_memory (mem := mem) (x0 := x0) (x1 := x1)) (M aw (UInt256.ofNat 106) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((62) + (memExpansionCost aw (UInt256.ofNat 106) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_code tail (t := 10881) rfl).drop 74 11155 rfl
  have r1 := r0.or d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 106) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1023) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 3540) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.pushConst (UInt256.ofNat 237684487542793012780631851008) (width := 13) (op := .PUSH13) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 13) rfl
  have r7 := r6.dup7 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 11172) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.push1 (UInt256.ofNat 20) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup3 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup6 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup8 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 246) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.shr d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 169) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jump d18.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11155_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11155) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11155_stack (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11155_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11155 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11198`. -/
def leanSphincsCreation_block_11198_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 1024) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 236)) x3)) :: x4 :: (x1 + (UInt256.ofNat 240)) :: (UInt256.ofNat 11198) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11198`. -/
def leanSphincsCreation_block_11198_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 138).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11198. -/
theorem leanSphincsCreation_block_11198 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11198) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11198_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11198_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 138) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 138) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11198) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 138) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11198) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push1 (UInt256.ofNat 240) d4.head (by evm_ov)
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
theorem leanSphincsCreation_block_11198_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11198) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11198_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11198_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11198 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11224`. -/
def leanSphincsCreation_block_11224_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 2048) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 226)) x3)) :: x4 :: (x1 + (UInt256.ofNat 460)) :: (UInt256.ofNat 11225) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11224`. -/
def leanSphincsCreation_block_11224_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 158).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11224. -/
theorem leanSphincsCreation_block_11224 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11224) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11224_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11224_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 158) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 158) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11224) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 158) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11225) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 460) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 226) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 2048) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11224_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11224) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11224_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11224_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11224 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11251`. -/
def leanSphincsCreation_block_11251_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 3072) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 216)) x3)) :: x4 :: (x1 + (UInt256.ofNat 680)) :: (UInt256.ofNat 11252) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11251`. -/
def leanSphincsCreation_block_11251_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 178).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11251. -/
theorem leanSphincsCreation_block_11251 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11251) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11251_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11251_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 178) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 178) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11251) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 178) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11252) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 680) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 216) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 3072) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11251_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11251) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11251_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11251_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11251 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11278`. -/
def leanSphincsCreation_block_11278_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 4096) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 206)) x3)) :: x4 :: (x1 + (UInt256.ofNat 900)) :: (UInt256.ofNat 11279) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11278`. -/
def leanSphincsCreation_block_11278_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 198).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11278. -/
theorem leanSphincsCreation_block_11278 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11278) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11278_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11278_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 198) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 198) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11278) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 198) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11279) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 900) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 206) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 4096) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11278_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11278) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11278_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11278_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11278 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11305`. -/
def leanSphincsCreation_block_11305_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 5120) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 196)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1120)) :: (UInt256.ofNat 11306) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11305`. -/
def leanSphincsCreation_block_11305_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 218).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11305. -/
theorem leanSphincsCreation_block_11305 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11305) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11305_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11305_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 218) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 218) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11305) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 218) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11306) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 1120) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 196) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 5120) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11305_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11305) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11305_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11305_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11305 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11332`. -/
def leanSphincsCreation_block_11332_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 6144) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 186)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1340)) :: (UInt256.ofNat 11333) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11332`. -/
def leanSphincsCreation_block_11332_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 238).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11332. -/
theorem leanSphincsCreation_block_11332 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11332) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11332_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11332_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 238) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 238) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11332) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 238) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11333) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 1340) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 186) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 6144) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11332_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11332) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11332_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11332_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11332 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11359`. -/
def leanSphincsCreation_block_11359_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 7168) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 176)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1560)) :: (UInt256.ofNat 11361) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11359`. -/
def leanSphincsCreation_block_11359_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 258).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11359. -/
theorem leanSphincsCreation_block_11359 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11359) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11359_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11359_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 258) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 258) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11359) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 258) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11361) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 1560) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 176) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 7168) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11359_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11359) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11359_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11359_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11359 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11387`. -/
def leanSphincsCreation_block_11387_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 8192) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 166)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1780)) :: (UInt256.ofNat 11389) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11387`. -/
def leanSphincsCreation_block_11387_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 278).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11387. -/
theorem leanSphincsCreation_block_11387 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11387) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11387_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11387_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 278) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 278) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11387) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 278) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11389) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 1780) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 166) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 8192) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11387_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11387) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11387_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11387_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11387 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11415`. -/
def leanSphincsCreation_block_11415_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 9216) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 156)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2000)) :: (UInt256.ofNat 11417) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11415`. -/
def leanSphincsCreation_block_11415_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 298).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11415. -/
theorem leanSphincsCreation_block_11415 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11415) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11415_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11415_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11415) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 298) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11417) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 2000) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 156) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 9216) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11415_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11415) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11415_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11415_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11415 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11443`. -/
def leanSphincsCreation_block_11443_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 10240) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 146)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2220)) :: (UInt256.ofNat 11445) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11443`. -/
def leanSphincsCreation_block_11443_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 318).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11443. -/
theorem leanSphincsCreation_block_11443 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11443) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11443_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11443_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 318) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 318) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11443) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 318) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11445) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 2220) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 146) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 10240) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11443_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11443) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11443_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11443_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11443 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11471`. -/
def leanSphincsCreation_block_11471_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 11264) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 136)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2440)) :: (UInt256.ofNat 11473) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11471`. -/
def leanSphincsCreation_block_11471_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 338).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11471. -/
theorem leanSphincsCreation_block_11471 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11471) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11471_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11471_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 338) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 338) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11471) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 338) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11473) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 2440) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 136) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 11264) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11471_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11471) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11471_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11471_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11471 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11499`. -/
def leanSphincsCreation_block_11499_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 12288) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 126)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2660)) :: (UInt256.ofNat 11501) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11499`. -/
def leanSphincsCreation_block_11499_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 358).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11499. -/
theorem leanSphincsCreation_block_11499 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11499) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11499_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11499_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 358) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 358) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11499) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 358) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11501) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 2660) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 126) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 12288) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11499_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11499) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11499_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11499_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11499 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11527`. -/
def leanSphincsCreation_block_11527_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 13312) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 116)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2880)) :: (UInt256.ofNat 11529) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11527`. -/
def leanSphincsCreation_block_11527_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 378).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11527. -/
theorem leanSphincsCreation_block_11527 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11527) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11527_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11527_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 378) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 378) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11527) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 378) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11529) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 2880) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 116) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 13312) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11527_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11527) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11527_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11527_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11527 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11555`. -/
def leanSphincsCreation_block_11555_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 14336) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 106)) x3)) :: x4 :: (x1 + (UInt256.ofNat 3100)) :: (UInt256.ofNat 11557) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11555`. -/
def leanSphincsCreation_block_11555_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 398).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11555. -/
theorem leanSphincsCreation_block_11555 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11555) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11555_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11555_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11555) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 398) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11557) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 3100) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 106) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 14336) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11555_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11555) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11555_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11555_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11555 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11583`. -/
def leanSphincsCreation_block_11583_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 15360) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 96)) x3)) :: x4 :: (x1 + (UInt256.ofNat 3320)) :: (UInt256.ofNat 11585) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11583`. -/
def leanSphincsCreation_block_11583_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 418).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11583. -/
theorem leanSphincsCreation_block_11583 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11583) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11583_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11583_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11583) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 418) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11585) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 3320) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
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
  have r11 := r10.push1 (UInt256.ofNat 96) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 15360) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 169) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11583_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11583) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11583_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11583_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11583 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincsCreation_block_11611`. -/
def leanSphincsCreation_block_11611_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 16384) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 86)) x3)) :: x4 :: (x1 + x2) :: R)

/-- Final memory for bytecode block summary `leanSphincsCreation_block_11611`. -/
def leanSphincsCreation_block_11611_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 438).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11611. -/
theorem leanSphincsCreation_block_11611 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11611) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11611_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11611_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.CreationBytecode.decodes_code tail (t := 11611) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 438) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 86) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 16384) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.or d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 169) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (j tail (UInt256.ofNat 169) hvalid) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincsCreation_block_11611_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanSphincs.leanSphincsCreationBytecode 0).contains (UInt256.ofNat 169) = true)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11611) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 169) (leanSphincsCreation_block_11611_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincsCreation_block_11611_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincsCreation_block_11611 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

end leanSphincsCreationBlocks
