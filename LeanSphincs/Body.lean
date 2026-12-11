import LeanSphincs.Entry
import LeanSphincs.KeccakBridge

/-!
# LeanSphincs: the body of `verify`

pcs 169 to 11480: the assembly block of `LeanSphincs.sol`, from its entry at pc 10469 with the
arguments on the stack to `RETURN` of one word, the model's verdict.

`trace_body` is a stub, and the proof of this repository: `HANDOFF.md` (sections 4 and 6) has the
map of the routines, their stack and memory conventions and the order to prove them in. Their
traces belong in files of their own (`TraceFors.lean`, `TraceChain.lean`, …), and this file
keeps the composition.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

section

variable {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- From the entry of the body the run returns the word of `Call.accepts`, or runs out of gas;
the accounts are those of the start. -/
theorem trace_body {a : Call.Args} (hd : Call.decode? ee.weiValue.toNat ee.calldata = some a)
    {aw : UInt256} {k C : ℕ}
    (h : RD fork leanSphincsBytecode ee g s0 (UInt256.ofNat 10469) (bodyStack ee) entryMemory aw
      ByteArray.empty σ k C) :
    RDret fork leanSphincsBytecode g s0 σ (Call.output (Call.accepts a)) := by
  sorry

end

end LeanSphincs
