import Reasoning.Reach
import LeanSphincs.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanSphincsBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `leanSphincs_block_11198`. -/
def leanSphincs_block_11198_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 2048) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 226)) x3)) :: x4 :: (x1 + (UInt256.ofNat 460)) :: (UInt256.ofNat 11225) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11198`. -/
def leanSphincs_block_11198_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 158).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11198. -/
theorem leanSphincs_block_11198 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11198) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11198_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11198_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 158) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 158) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11198) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11198_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11198) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11198_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11198_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11198 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11225`. -/
def leanSphincs_block_11225_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 3072) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 216)) x3)) :: x4 :: (x1 + (UInt256.ofNat 680)) :: (UInt256.ofNat 11252) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11225`. -/
def leanSphincs_block_11225_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 178).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11225. -/
theorem leanSphincs_block_11225 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11225) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11225_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11225_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 178) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 178) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11225) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11225_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11225) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11225_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11225_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11225 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11252`. -/
def leanSphincs_block_11252_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 4096) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 206)) x3)) :: x4 :: (x1 + (UInt256.ofNat 900)) :: (UInt256.ofNat 11279) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11252`. -/
def leanSphincs_block_11252_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 198).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11252. -/
theorem leanSphincs_block_11252 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11252) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11252_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11252_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 198) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 198) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11252) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11252_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11252) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11252_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11252_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11252 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11279`. -/
def leanSphincs_block_11279_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 5120) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 196)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1120)) :: (UInt256.ofNat 11306) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11279`. -/
def leanSphincs_block_11279_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 218).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11279. -/
theorem leanSphincs_block_11279 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11279) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11279_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11279_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 218) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 218) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11279) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11279_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11279) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11279_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11279_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11279 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11306`. -/
def leanSphincs_block_11306_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 6144) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 186)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1340)) :: (UInt256.ofNat 11333) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11306`. -/
def leanSphincs_block_11306_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 238).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11306. -/
theorem leanSphincs_block_11306 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11306) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11306_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11306_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 238) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 238) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11306) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11306_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11306) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11306_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11306_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11306 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11333`. -/
def leanSphincs_block_11333_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 7168) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 176)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1560)) :: (UInt256.ofNat 11361) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11333`. -/
def leanSphincs_block_11333_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 258).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11333. -/
theorem leanSphincs_block_11333 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11333) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11333_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11333_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 258) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 258) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11333) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11333_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11333) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11333_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11333_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11333 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11361`. -/
def leanSphincs_block_11361_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 8192) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 166)) x3)) :: x4 :: (x1 + (UInt256.ofNat 1780)) :: (UInt256.ofNat 11389) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11361`. -/
def leanSphincs_block_11361_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 278).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11361. -/
theorem leanSphincs_block_11361 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11361) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11361_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11361_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 278) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 278) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11361) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11361_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11361) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11361_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11361_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11361 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11389`. -/
def leanSphincs_block_11389_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 9216) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 156)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2000)) :: (UInt256.ofNat 11417) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11389`. -/
def leanSphincs_block_11389_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 298).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11389. -/
theorem leanSphincs_block_11389 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11389) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11389_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11389_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 298) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11389) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11389_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11389) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11389_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11389_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11389 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11417`. -/
def leanSphincs_block_11417_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 10240) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 146)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2220)) :: (UInt256.ofNat 11445) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11417`. -/
def leanSphincs_block_11417_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 318).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11417. -/
theorem leanSphincs_block_11417 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11417) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11417_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11417_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 318) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 318) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11417) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11417_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11417) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11417_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11417_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11417 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11445`. -/
def leanSphincs_block_11445_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 11264) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 136)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2440)) :: (UInt256.ofNat 11473) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11445`. -/
def leanSphincs_block_11445_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 338).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11445. -/
theorem leanSphincs_block_11445 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11445) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11445_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11445_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 338) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 338) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11445) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11445_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11445) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11445_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11445_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11445 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11473`. -/
def leanSphincs_block_11473_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 12288) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 126)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2660)) :: (UInt256.ofNat 11501) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11473`. -/
def leanSphincs_block_11473_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 358).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11473. -/
theorem leanSphincs_block_11473 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11473) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11473_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11473_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 358) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 358) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11473) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11473_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11473) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11473_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11473_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11473 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11501`. -/
def leanSphincs_block_11501_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 13312) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 116)) x3)) :: x4 :: (x1 + (UInt256.ofNat 2880)) :: (UInt256.ofNat 11529) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11501`. -/
def leanSphincs_block_11501_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 378).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11501. -/
theorem leanSphincs_block_11501 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11501) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11501_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11501_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 378) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 378) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11501) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11501_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11501) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11501_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11501_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11501 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11529`. -/
def leanSphincs_block_11529_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 14336) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 106)) x3)) :: x4 :: (x1 + (UInt256.ofNat 3100)) :: (UInt256.ofNat 11557) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11529`. -/
def leanSphincs_block_11529_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 398).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11529. -/
theorem leanSphincs_block_11529 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11529) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11529_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11529_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 398) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11529) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11529_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11529) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11529_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11529_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11529 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11557`. -/
def leanSphincs_block_11557_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 15360) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 96)) x3)) :: x4 :: (x1 + (UInt256.ofNat 3320)) :: (UInt256.ofNat 11585) :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11557`. -/
def leanSphincs_block_11557_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 418).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11557. -/
theorem leanSphincs_block_11557 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11557) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11557_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11557_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 418) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11557) rfl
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
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11557_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11557) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11557_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11557_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11557 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11585`. -/
def leanSphincs_block_11585_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.ofNat 16384) (UInt256.land (UInt256.shiftRight x5 (UInt256.ofNat 86)) x3)) :: x4 :: (x1 + x2) :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11585`. -/
def leanSphincs_block_11585_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 438).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11585. -/
theorem leanSphincs_block_11585 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11585) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11585_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11585_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 438) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11585) rfl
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
  have r12 := r11.jump d11.head (LeanSphincs.Bytecode.jumpdest_code (t := 169) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11585_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11585) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 169) (leanSphincs_block_11585_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (leanSphincs_block_11585_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11585 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11604`. -/
def leanSphincs_block_11604_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {x12 : UInt256} {x13 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 96) (UInt256.ofNat 382) (x0.toByteArray.write 0 mem (UInt256.ofNat 458).toNat 32)) :: (x13 + (UInt256.ofNat 3760)) :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R)

/-- Final memory for bytecode block summary `leanSphincs_block_11604`. -/
def leanSphincs_block_11604_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 458).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 11604. -/
theorem leanSphincs_block_11604 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11604) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (leanSphincs_block_11604_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (R := R)) (leanSphincs_block_11604_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 382)) rdata σ (k + 12) (C + ((36) + (memExpansionCost aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 458) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (UInt256.ofNat 382)) + (30 + 6 * (((UInt256.ofNat 382).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11604) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 458) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 382) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push1 (UInt256.ofNat 96) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genKeccak256 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 3760) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup15 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 6641) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (LeanSphincs.Bytecode.jumpdest_code (t := 6641) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11604_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11604) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (leanSphincs_block_11604_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (R := R)) (leanSphincs_block_11604_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11604 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11625`. -/
def leanSphincs_block_11625_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.land (UInt256.shiftRight x10 (UInt256.ofNat 40)) (UInt256.ofNat 31)) :: (x11 + (UInt256.ofNat 4564)) :: (UInt256.lor x2 x1) :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R)

/-- Automatically generated RD summary for bytecode block at pc 11625. -/
theorem leanSphincs_block_11625 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 15 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11625) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 9098) (leanSphincs_block_11625_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) mem aw rdata σ (k + 16) (C + ((51))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11625) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.or d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 4564) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup12 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 31) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup12 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 40) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 9098) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 9098) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11625_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 15 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11625) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 9098) (leanSphincs_block_11625_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11625 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11647`. -/
def leanSphincs_block_11647_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (x8 + (UInt256.ofNat 4664)) :: (UInt256.lor (UInt256.lor (UInt256.lor x6 (UInt256.land (UInt256.shiftLeft x7 (UInt256.ofNat 51)) (UInt256.ofNat 21267627650149050314790489017234227200))) (UInt256.land (UInt256.shiftLeft x7 (UInt256.ofNat 16)) (UInt256.ofNat 571849066284996100096))) (UInt256.ofNat 374144419156711147060143317175368453031918731001856)) :: (UInt256.ofNat 11751) :: (UInt256.ofNat 374144419156711147060301773500396981707105818902528) :: (UInt256.lor x6 (UInt256.land (UInt256.shiftLeft x7 (UInt256.ofNat 51)) (UInt256.ofNat 21267627650149050314790489017234227200))) :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 11647. -/
theorem leanSphincs_block_11647 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11647) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (leanSphincs_block_11647_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw rdata σ (k + 27) (C + ((84))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11647) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 374144419156711147060301773500396981707105818902528) (width := 22) (op := .PUSH22) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 22) rfl
  have r3 := r2.push2 (UInt256.ofNat 11751) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.pushConst (UInt256.ofNat 21267627650149050314790489017234227200) (width := 16) (op := .PUSH16) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 16) rfl
  have r5 := r4.dup11 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 51) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup10 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.or d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 374144419156711147060143317175368453031918731001856) (width := 22) (op := .PUSH22) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 22) rfl
  have r13 := r12.pushConst (UInt256.ofNat 571849066284996100096) (width := 9) (op := .PUSH9) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 9) rfl
  have r14 := r13.dup13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 16) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup6 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.or d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 4664) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.dup14 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (UInt256.ofNat 6641) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.jump d26.head (LeanSphincs.Bytecode.jumpdest_code (t := 6641) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r27 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11647_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11647) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (leanSphincs_block_11647_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11647 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11751`. -/
def leanSphincs_block_11751_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.land (UInt256.shiftRight x9 (UInt256.ofNat 48)) (UInt256.ofNat 31)) :: (x10 + (UInt256.ofNat 5468)) :: (UInt256.lor x2 x1) :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R)

/-- Automatically generated RD summary for bytecode block at pc 11751. -/
theorem leanSphincs_block_11751 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11751) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 9098) (leanSphincs_block_11751_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem aw rdata σ (k + 16) (C + ((51))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11751) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.or d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 5468) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup11 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 31) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup11 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 48) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 9098) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (LeanSphincs.Bytecode.jumpdest_code (t := 9098) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11751_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11751) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 9098) (leanSphincs_block_11751_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11751 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanSphincs_block_11773`. -/
def leanSphincs_block_11773_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (x7 + (UInt256.ofNat 5568)) :: (UInt256.lor (UInt256.lor x5 (UInt256.land (UInt256.shiftLeft x6 (UInt256.ofNat 11)) (UInt256.ofNat 19342794667089993085747200))) (UInt256.ofNat 748288838313422294120286634350736906063837462003712)) :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Automatically generated RD summary for bytecode block at pc 11773. -/
theorem leanSphincs_block_11773 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11773) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (leanSphincs_block_11773_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw rdata σ (k + 17) (C + ((54))) := by
  let r0 := h
  have d0 := LeanSphincs.Bytecode.decodes_code (t := 11773) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 748288838313422294120286634350736906063837462003712) (width := 22) (op := .PUSH22) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 22) rfl
  have r3 := r2.pushConst (UInt256.ofNat 19342794667089993085747200) (width := 11) (op := .PUSH11) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 11) rfl
  have r4 := r3.dup9 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 11) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup8 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.or d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 5568) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.dup10 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 6641) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (LeanSphincs.Bytecode.jumpdest_code (t := 6641) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanSphincs_block_11773_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 11773) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanSphincs.leanSphincsBytecode ee g s0 (UInt256.ofNat 6641) (leanSphincs_block_11773_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanSphincs_block_11773 hstack h)
  exact ⟨_, k', C', h'⟩

end leanSphincsBlocks
