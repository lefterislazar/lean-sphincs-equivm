import LeanSphincs.BytecodeFacts
import LeanSphincs.Call

/-!
# LeanSphincs: from the first instruction to the body of `verify`

pcs 0 to 168 (`LeanSphincs.report.md`; `HANDOFF.md`, section 3): the free-memory pointer, the
size of the calldata, the selector, the call value and the decoding of the five arguments. The
run reaches pc 10469, the body of `verify`, with the arguments on the stack (`bodyStack`) exactly
when `Call.decode?` gives them, and `REVERT` (pcs 13, 32, 165) otherwise.

The two theorems are stubs: the proof is the composition of the summaries of blocks 0 to 165 of
`RuntimeBlocks_001.lean`, and what it has to add is the word arithmetic that relates their
branch conditions to `Call.decode?`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

/-- The word of the calldata at `i`, as the summaries write `CALLDATALOAD`. -/
def cdWord (ee : ExecutionEnv) (i : ℕ) : UInt256 :=
  uInt256OfByteArray (ee.calldata.readBytes i 32)

/-- The stack at pc 10469, top first: `P`, `root`, `m0`, `m1`, `sig.offset`, `sig.length`. There
is no return address: the body ends in `RETURN`. -/
def bodyStack (ee : ExecutionEnv) : List UInt256 :=
  [cdWord ee 4, cdWord ee 36, cdWord ee 68, cdWord ee 100, UInt256.ofNat 36 + cdWord ee 132,
    cdWord ee (UInt256.ofNat 4 + cdWord ee 132).toNat]

/-- The memory at pc 10469: the free-memory pointer the compiler stores first, which the body
overwrites. -/
def entryMemory : ByteArray :=
  leanSphincsBlocks.leanSphincs_block_0_taken_memory (mem := ByteArray.empty)

section

variable {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- Calldata that does not decode, or a call with value: the run reverts. -/
theorem trace_entry_revert
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 0) [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hsz : ee.calldata.size < UInt256.size)
    (hd : Call.decode? ee.weiValue.toNat ee.calldata = none) :
    RDrev fork leanSphincsBytecode g s0 := by
  sorry

/-- Calldata that decodes: the run reaches the body with the arguments on the stack. -/
theorem trace_entry
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 0) [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hsz : ee.calldata.size < UInt256.size) {a : Call.Args}
    (hd : Call.decode? ee.weiValue.toNat ee.calldata = some a) :
    ∃ aw k C, RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 10469) (bodyStack ee) entryMemory
      aw ByteArray.empty σ k C := by
  sorry

end

end LeanSphincs
