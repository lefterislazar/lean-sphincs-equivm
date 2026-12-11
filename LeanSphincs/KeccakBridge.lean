import Ethereum.Crypto.Keccak256
import LeanSphincs.Call

/-!
# LeanSphincs: the model's Keccak-256 is the EVM's

The model computes Keccak-256 with its own sponge and its own Keccak-f[1600]
(`formal/Scheme/Keccak.lean`); the EVM's `KECCAK256` is evmlean's `Ethereum.KEC`
(`Ethereum/Crypto/Keccak256.lean`). The two are different Lean programs for the same function,
and the proof needs them equal on every input: this is its one obligation that is not about the
contract.

Both theorems are stubs. evmlean proves its kernel-friendly `hash` equal to a `referenceHash` on
`Vector UInt64 25` (`hash_eq_referenceHash`), the state type of the model, which is the side to
compare with. The `#guard`s check the statements on inputs around the 136-byte block boundary.
-/

open OracleComp OracleSpec

namespace LeanSphincs

open leanSphincs

/-- The model's Keccak-256 over Keccak-f[1600] is evmlean's. -/
theorem digestBytes_keccak256 (data : List UInt8) :
    Keccak.digestBytes (Keccak.keccak256 data) = (Ethereum.KEC ⟨data.toArray⟩).toList := by
  sorry

/-- The scheme's hash, run over Keccak-f[1600], is evmlean's: the form the traces use. -/
theorem run_keccak256 (data : Spec.Bytes) :
    Call.run (Spec.keccak256 data) = (Ethereum.KEC ⟨data.toArray⟩).toList := by
  sorry

/-- The bytes `0, 1, …, n - 1`, modulo `256`. -/
private def ramp (n : ℕ) : List UInt8 := (List.range n).map Nat.toUInt8

#guard [0, 1, 3, 58, 62, 76, 132, 135, 136, 137, 271, 272, 273, 328, 400].all fun n ↦
  Keccak.digestBytes (Keccak.keccak256 (ramp n)) = (Ethereum.KEC ⟨(ramp n).toArray⟩).toList ∧
  Call.run (Spec.keccak256 (ramp n)) = (Ethereum.KEC ⟨(ramp n).toArray⟩).toList

end LeanSphincs
