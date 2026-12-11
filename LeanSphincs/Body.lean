import LeanSphincs.Entry
import LeanSphincs.KeccakBridge
import LeanSphincs.TraceMain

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
  have hok : decodeOk ee.weiValue.toNat ee.calldata := by
    by_contra hn
    rw [← decode_none_iff] at hn
    rw [hn] at hd; cases hd
  have ha : a = Call.Args.mk (Call.bytesAt ee.calldata 4 32) (Call.bytesAt ee.calldata 36 32)
      (Call.bytesAt ee.calldata 68 32) (Call.bytesAt ee.calldata 100 32)
      (Call.bytesAt ee.calldata (Call.wordAt ee.calldata 132 + 36)
        (Call.wordAt ee.calldata (Call.wordAt ee.calldata 132 + 4))) := by
    unfold Call.decode? at hd
    dsimp only at hd
    split_ifs at hd with hc
    exact (Option.some.inj hd).symm
  subst ha
  obtain ⟨-, h255, -, -, hoff, -, -, hend⟩ := hok
  have wbw : ∀ i, wb32 (cdWord ee i) (Call.bytesAt ee.calldata i 32) := fun i =>
    ⟨by simp [Call.bytesAt], fun j hj => by
      rw [cdWord, wbyte_calldataload _ _ _ hj, getD_bytesAt _ _ _ _ hj, UInt8.ofNat_toNat]⟩
  have hc132 : (cdWord ee 132).toNat = Call.wordAt ee.calldata 132 := cdw_toNat _ _
  have hoffw : (UInt256.ofNat 36 + cdWord ee 132).toNat = Call.wordAt ee.calldata 132 + 36 := by
    rw [uadd_toNat, hc132, show (UInt256.ofNat 36).toNat = 36 from rfl,
      Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]; ring
  have h4w : (UInt256.ofNat 4 + cdWord ee 132).toNat = Call.wordAt ee.calldata 132 + 4 := by
    rw [uadd_toNat, hc132, show (UInt256.ofNat 4).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]; ring
  have hlenw : (cdWord ee (UInt256.ofNat 4 + cdWord ee 132).toNat).toNat =
      Call.wordAt ee.calldata (Call.wordAt ee.calldata 132 + 4) := by
    rw [h4w]; exact cdw_toNat _ _
  have hsig : memHas ee.calldata (UInt256.ofNat 36 + cdWord ee 132).toNat
      (Call.bytesAt ee.calldata (Call.wordAt ee.calldata 132 + 36)
        (Call.wordAt ee.calldata (Call.wordAt ee.calldata 132 + 4))) := by
    rw [hoffw]
    intro i hi
    rw [getD_bytesAt _ _ _ _ (by simpa [Call.bytesAt] using hi)]
  have := main_spec (R := []) (by simp) (wbw 4) (wbw 36) (wbw 68) (wbw 100)
    (by simp [Call.bytesAt, hlenw]) hsig (by rw [hoffw, hlenw]; omega) (by omega) h
  have e : Call.accepts (Call.Args.mk (Call.bytesAt ee.calldata 4 32) (Call.bytesAt ee.calldata 36 32)
      (Call.bytesAt ee.calldata 68 32) (Call.bytesAt ee.calldata 100 32)
      (Call.bytesAt ee.calldata (Call.wordAt ee.calldata 132 + 36)
        (Call.wordAt ee.calldata (Call.wordAt ee.calldata 132 + 4)))) =
      (Call.zeros ((Call.bytesAt ee.calldata 4 32).drop 18) && Call.zeros ((Call.bytesAt ee.calldata 36 32).drop 18) &&
        Call.zeros ((Call.bytesAt ee.calldata 100 32).drop 4) &&
        Pure.verifyP ((Call.bytesAt ee.calldata 4 32).take 18 ++ (Call.bytesAt ee.calldata 36 32).take 18)
          (Call.bytesAt ee.calldata 68 32 ++ (Call.bytesAt ee.calldata 100 32).take 4)
          (Call.bytesAt ee.calldata (Call.wordAt ee.calldata 132 + 36)
            (Call.wordAt ee.calldata (Call.wordAt ee.calldata 132 + 4)))) := by
    unfold Call.accepts
    rw [Pure.run_verify]
    rfl
  rw [e]; exact this

end

end LeanSphincs
