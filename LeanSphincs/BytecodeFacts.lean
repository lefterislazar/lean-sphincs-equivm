import LeanSphincs.RuntimeBlocks_001
import LeanSphincs.RuntimeBlocks_002
import LeanSphincs.RuntimeBlocks_003
import LeanSphincs.RuntimeBlocks_004
import LeanSphincs.RuntimeBlocks_005
import LeanSphincs.RuntimeBlocks_006
import LeanSphincs.RuntimeBlocks_007
import LeanSphincs.RuntimeBlocks_008
import LeanSphincs.RuntimeBlocks_009
import Reasoning.WordArithmetic
import Reasoning.MemCascade

/-!
# LeanSphincs: the runtime bytecode and its block summaries

The import point of the proof about the runtime bytecode (`Entry.lean`, `Body.lean` and the
trace files the proof adds).
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanSphincs

set_option maxRecDepth 2000000

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination.
For a literal offset both hypotheses are `rfl`. -/
theorem leanSphincsJumpdest {pc : UInt256} {s : List EVM.Disassembly.Instr}
    (h : Bytecode.tree.get? pc.toNat = some s) (hjd : EVM.Disassembly.startsJD s = true) :
    (D_J leanSphincsBytecode 0).contains pc = true := by
  have hj := Bytecode.jumpdest_code h hjd pc.val.isLt
  rw [u256_ofNat_toNat] at hj
  exact hj

end LeanSphincs
