import Reasoning.Reach
import Reasoning.Initcode
import LeanSphincs.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanSphincs.leanSphincsCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 11486. -/
theorem leanSphincsCreation_block_11486 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11486) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RDret fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) g s0 σ (((UInt256.land (UInt256.eq (UInt256.land x0 x2) x3) (UInt256.isZero (UInt256.lor (UInt256.shiftLeft x1 (UInt256.ofNat 144)) (UInt256.shiftLeft x4 (UInt256.ofNat 32))))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_last tail).drop 0 11486 rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 144) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.eq d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push0 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  exact RD.genRet r17 d17.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 11507. -/
theorem leanSphincsCreation_block_11507 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11507) R mem aw rdata σ k C)
    : RDinvalid fork (LeanSphincs.leanSphincsCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (LeanSphincs.CreationBytecode.decodes_last tail).drop 18 11507 rfl
  exact RD.invalid r0 d0.head

end leanSphincsCreationBlocks
