import Scheme.Spec

/-!
# A call of the verifier, according to the model

The model is leanSPHINCS as ethereum/lean-sphincs specifies it: `leanSphincs.Spec.verify` of
`formal/Scheme/Spec.lean`, a computation that calls a permutation `π`. This file says what a
message to the contract does according to it, in three steps:

* `run`: the model over Keccak-f[1600], the permutation of the EVM's `KECCAK256`;
* `decode?`: the arguments of `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig)`
  in the calldata, where the bytecode does not revert;
* `accepts`: the word the bytecode returns for them, `Spec.verify` of the 36-byte key, the
  36-byte message and the signature, and `false` when a byte that must be zero is not.

`call` composes them and `output` is the return data. Nothing here mentions the EVM: the file
imports the model only, and `BytecodeModel.lean` states the theorem that links the two.

`decode?` is written from the bytecode (pcs 0 to 168, `HANDOFF.md` section 3) and `accepts` from
the contract's documentation and its last two lines; `VectorTest.lean` runs both against the
bytecode.
-/

open OracleComp OracleSpec

namespace LeanSphincs.Call

open leanSphincs leanSphincs.Spec leanSphincs.Model

/-! ### The model over Keccak-f[1600]

`keccakF` and `run` are those of upstream's `formal/Tests/Spec.lean` (`Tests.Spec.keccakF`,
`Tests.Spec.run`), which its known-answer tests run the scheme with. They are copied, not
imported: EquiVM's `Tests` library (glob `Tests.+`) claims every module under `Tests`, so
upstream's `Tests.Spec` cannot be imported next to EquiVM. -/

/-- The model's oracles answered by Keccak-f[1600] (no coin and no inverse call is made). -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakF x)

/-! ### The calldata -/

/-- The `n` bytes of the calldata from `i`; a byte past its end is zero, as `CALLDATALOAD` and
`CALLDATACOPY` read it. -/
def bytesAt (cd : ByteArray) (i n : ℕ) : Bytes :=
  (List.range n).map fun k ↦ cd.data.getD (i + k) 0

/-- The word of the calldata at `i`, as a number. -/
def wordAt (cd : ByteArray) (i : ℕ) : ℕ := toNat (bytesAt cd i 32)

/-- The selector of `verify(bytes32,bytes32,bytes32,bytes32,bytes)`. -/
def selector : Bytes := [0xf2, 0xfd, 0x7e, 0x98]

/-- The arguments of a call: the four words and the signature. -/
structure Args where
  P : Bytes
  root : Bytes
  m0 : Bytes
  m1 : Bytes
  sig : Bytes

/-- The arguments of a message with call value `value` and calldata `cd`, or `none` where the
bytecode reverts. `off` is the word at 132, the offset of the signature from byte 4, and `len`
the word it points to, the length of the signature.

The bytecode compares the calldata's size as a signed word twice, so a size from `2^255` reverts;
no check asks that `off` be 160 or that the signature end where the calldata does. -/
def decode? (value : ℕ) (cd : ByteArray) : Option Args :=
  let off := wordAt cd 132
  let len := wordAt cd (off + 4)
  if 164 ≤ cd.size ∧ cd.size < 2 ^ 255 ∧ bytesAt cd 0 4 = selector ∧ value = 0 ∧
      off < 2 ^ 64 ∧ off + 35 < cd.size ∧ len < 2 ^ 64 ∧ off + len + 36 ≤ cd.size then
    some {
      P := bytesAt cd 4 32, root := bytesAt cd 36 32, m0 := bytesAt cd 68 32,
      m1 := bytesAt cd 100 32, sig := bytesAt cd (off + 36) len }
  else none

/-! ### The verdict -/

/-- Every byte is zero. -/
def zeros (x : Bytes) : Bool := x.all (· == 0)

/-- What the bytecode returns for decoded arguments. The public key is the first `N` bytes of
`P` and of `root`, the message `m0` and the first 4 bytes of `m1`; the bytes after them must be
zero, and then the answer is the model's. A signature of another length than `SIG` is refused by
`Spec.verify` itself. -/
def accepts (a : Args) : Bool :=
  zeros (a.P.drop N) && zeros (a.root.drop N) && zeros (a.m1.drop (MSG_LEN - 32)) &&
    run (verify (a.P.take N ++ a.root.take N) (a.m0 ++ a.m1.take (MSG_LEN - 32)) a.sig)

/-- A message to the contract: `none` when it reverts, the `bool` it returns otherwise. -/
def call (value : ℕ) (cd : ByteArray) : Option Bool := (decode? value cd).map accepts

/-- The return data of a call that returns `b`: one word. -/
def output (b : Bool) : ByteArray := ⟨(Array.replicate 31 0).push (if b then 1 else 0)⟩

end LeanSphincs.Call
