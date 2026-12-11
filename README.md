# leanSPHINCS verifier: the bytecode against the model (in progress)

A machine-checked proof, with [EquiVM](https://github.com/argotorg/EquiVM), that the EVM
verifier of [leanSPHINCS](https://github.com/ethereum/lean-sphincs) computes what that
repository's Lean specification of the scheme says.

**Status: ready to prove, nothing proved yet.** The bytecode is pinned, the model is ported, the
theorem is stated and assembled from six stubs (`sorry`), and the bytecode agrees with the
statement on 93 test calls. [LeanSphincs/HANDOFF.md](LeanSphincs/HANDOFF.md) is the starting
point of the proof.

## The bytecode

`evm/src/LeanSphincs.sol` of ethereum/lean-sphincs is one function,
`verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes calldata sig) returns (bool)`,
whose body is one assembly block that upstream generates (`evm/gen.py`), with the hash chains
and the tree paths unrolled.

The bytecode here is that contract compiled as upstream's `evm/foundry.toml` says: solc 0.8.39,
via-IR, optimizer with 1,000,000 runs, EVM version `cancun`. The runtime code is 11,535 bytes
and the creation code 11,561, both byte-identical to what `forge build` gives on upstream's
`evm/`. The sources are those of the commit in `LeanSphincs/contracts/lean-sphincs/COMMIT`.

## The model

Upstream's specification of the scheme, `formal/Scheme/Spec.lean`: the one its security proof
is about. Its `verify` is a computation that calls a permutation, and the theorem runs it over
Keccak-f[1600].

Upstream is on Lean 4.36 and EquiVM on Lean 4.29, so [formal/](formal/) has a port of the files
that define the scheme. A script writes it from the pinned upstream files, and
[formal/README.md](formal/README.md) lists what differs: the module headers, the paths of
imports, and one line of a definition the scheme does not use.

## The theorem

```lean
theorem leanSphincsBytecode_model {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanSphincsBytecode) (hsize : I.calldata.size < UInt256.size) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      match Call.call I.weiValue.toNat I.calldata with
      | some b => ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') (Call.output b))
      | none => ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o)
```

Run as a message on any state with any gas, the runtime bytecode runs out of gas, or does what
`Call.call` says: it reverts when the calldata is not a call of `verify` or the message has
value, and otherwise returns one word and leaves the accounts as they were. The word is
`leanSphincs.Spec.verify` of the model on the 36-byte key, the 36-byte message and the
signature, and `false` when a byte of `P`, `root` or `m1` that must be zero is not
([LeanSphincs/Call.lean](LeanSphincs/Call.lean)).

It is not proved: `BytecodeModel.lean` derives it from stubs in `Entry.lean`, `Body.lean` and
`KeccakBridge.lean`. `Constructor.lean` states, also as a stub, that the creation code returns
the runtime code.

## Layout

| Path | Content |
|---|---|
| `formal/` | the model: upstream's scheme, ported; `port.py` writes it from `formal/upstream/`, the pinned originals |
| `LeanSphincs/Call.lean` | a call of the verifier according to the model |
| `LeanSphincs/BytecodeModel.lean` | the theorem, from the stubs |
| `LeanSphincs/Entry.lean`, `Body.lean`, `KeccakBridge.lean`, `Constructor.lean` | the stubs |
| `LeanSphincs/BytecodeFacts.lean` | the import point of the bytecode and its block summaries |
| `LeanSphincs/VectorTest.lean`, `vectors/` | the bytecode against the model on test calls |
| `LeanSphincs/HANDOFF.md` | provenance, the audit of the bytecode, and what the proof needs |
| `LeanSphincs/Bytecode.lean`, `CreationBytecode.lean`, `Selectors.lean`, `RuntimeBlocks_*.lean`, `CreationBlocks_*.lean` | generated: the bytecode, its disassembly and its block summaries |
| `LeanSphincs/LeanSphincs.report.md` | the bytecode report: blocks, routines, source positions |
| `LeanSphincs/runtime.hex`, `creation.hex`, `LeanSphincs.*.json`, `sources.sha256` | the compiler's artifacts |
| `LeanSphincs/contracts/lean-sphincs/` | the pinned upstream files of the contract, with their paths and licenses |

## Build

```sh
lake exe cache get                      # Mathlib's compiled files
lake build
```

## Checks

```sh
python3 formal/port.py --check                        # the model is the port of the pinned files
python3 .lake/packages/EquiVM/scripts/scaffold.py check \
  --dir LeanSphincs --contract LeanSphincs --module LeanSphincs   # the Lean files are the artifacts
lake env lean --run LeanSphincs/VectorTest.lean       # the bytecode against the model, 5 minutes
```

`lake build Formal` also runs upstream's known-answer tests of the model.
