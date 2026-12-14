# leanSPHINCS verifier: the bytecode against the model

A machine-checked proof, with [EquiVM](https://github.com/argotorg/EquiVM), that the EVM
verifier of [leanSPHINCS](https://github.com/ethereum/lean-sphincs) computes what that
repository's Lean specification of the scheme says.

This branch proves the verifier of [pull request 90](https://github.com/ethereum/lean-sphincs/pull/90)
(`sphincs-160`), as merged into upstream's `main` at `b8baf1b`: hash values of 20 bytes, 17 FORS
trees, 40 WOTS+C chains with digits summing to 375, layers of heights 5, 5 and 20, a 40-byte
message and signatures of 6,772 bytes.

**Status: proved.** The three theorems below are proved with no `sorry` and no axiom beyond Lean's
three (`propext`, `Classical.choice`, `Quot.sound`). The proof uses no `native_decide` and no
`bv_decide`. Writing the proof found no input on which the bytecode and the model differ.

## What is established

### The runtime code computes the model's verdict

```lean
theorem leanSphincsBytecode_model {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanSphincsBytecode) (hsize : I.calldata.size < UInt256.size) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      match Call.call I.weiValue.toNat I.calldata with
      | some b => ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') (Call.output b))
      | none => ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o)
```

The theorem covers forks from Cancun to Osaka, every world state `σ`, every amount of gas `g` and every message
`I` whose code is the pinned runtime bytecode. Executed by evmlean's `Ξ` (message execution),
the bytecode does one of three things:

- **It runs out of gas.** The theorem gives no gas bound. It says what the code computes when it
  finishes, not that a given gas limit is enough.
- **It reverts**, exactly when `Call.call` is `none`. That happens when the calldata is not an
  ABI call of `verify(bytes32,bytes32,bytes32,bytes32,bytes)` as `Call.decode?` reads it, or
  when the message carries value.
- **It succeeds and returns one 32-byte word**, the ABI `bool` `Call.output b` with
  `b = Call.accepts a`. It leaves the accounts `σ` unchanged.

`Call.accepts` ([LeanSphincs/Call.lean](LeanSphincs/Call.lean)) is

```
zeros (P.drop 20) && zeros (root.drop 20) && zeros (m1.drop 8) &&
  leanSphincs.Spec.verify (P.take 20 ++ root.take 20) (m0 ++ m1.take 8) sig
```

It is run over Keccak-f[1600]. `leanSphincs.Spec.verify` is upstream's specification,
`formal/Scheme/Spec.lean`, imported unchanged from the pinned commit. Upstream's security
argument is about this same function. The contract packs the 20-byte key halves and the
40-byte message into `bytes32` words, so the bytes that do not fit must be zero: the verifier
returns `false` when one is not.

`Call.decode?` is the decoding the entry code does, written as a definition and kept as part of
the statement. Section 3 of [LeanSphincs/HANDOFF.md](LeanSphincs/HANDOFF.md) lists what it
accepts:

- the calldata size is checked as a signed word;
- the signature's offset is not required to be the canonical one;
- bytes may come after the signature.

### The creation code deploys the runtime code

```lean
theorem leanSphincsCreation_deploys {σ σ₀ A I} {g : UInt256} {tail : ByteArray}
    (hcode : I.code = leanSphincsCreationBytecode ++ tail) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      if I.weiValue = UInt256.ofNat 0 then
        ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') leanSphincsBytecode)
      else ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o)
```

Followed by any bytes, the creation code either runs out of gas or returns exactly the runtime
code above. It reverts if it is sent value.

### The contract refines a Solidity-like specification

```lean
theorem contract_refines :
    contractRefinement SteleSpec.config leanSphincsCreationBytecode SteleSpec.contract
```

`SteleSpec.contract` ([LeanSphincs/Spec.lean](LeanSphincs/Spec.lean)) is a compact Stele
specification of the verifier, written in Solidity syntax: a constructor that rejects value and
`verify`, with one internal function per function of the model (`adrs`, `th`, `chain`, `wotsPk`,
`climb`, `forsRoot`, `forsPk`, `verifyLayer`). It has loops and byte strings where the contract's
assembly unrolls everything into scratch memory, about 130 lines for the contract's 650.

`contractRefinement` is EquiVM's notion of refinement at every supported fork. Deployed from the
creation code, the contract's every message either runs out of gas or ends as a run of the
specification does:

- the same return data and the same accounts on success;
- a revert when the specification reverts, finds no function for the selector, or cannot decode
  the arguments with solc 0.8's calldata decoder.

The proof goes through the model (`Refinement.lean`): `leanSphincsBytecode_model` gives the
bytecode's outcome as `Call.call`, and the specification is shown to compute the same thing:

- its decoder accepts the calldata exactly where `Call.decode?` does (`SteleDecode.lean`);
- each internal function returns the model's value (`SteleFuns.lean`);
- `verify`'s body returns `Call.accepts` and reverts on value (`SteleVerify.lean`).

Each internal function of the specification thus equals the model's function, which makes it a
reading aid for the model as well as for the contract.

### What is trusted

- **Lean's kernel** and the three axioms above.
- **evmlean's semantics of the EVM** (`Ξ` and the instructions it runs). Both theorems are about
  this model of the EVM.
- **The statement:**
  - upstream's `Spec.lean`;
  - `Call.lean`, meaning `Call.decode?`, `Call.accepts` and `Call.output`, which are written
    here, and upstream's `Tests.Spec.run`, which runs the model over Keccak-f[1600] and which
    `Call.lean` imports from upstream's tests;
  - the bytecode itself, `Bytecode.lean` and `CreationBytecode.lean`, generated from the
    compiler's output. The checks below tie these to the pinned sources.

The rest is proved: the block summaries, which EquiVM generates as theorems and Lean checks, and
the agreement of the model's Keccak-256 with the EVM's `KECCAK256` (`KeccakBridge.lean`).

## The bytecode

`evm/src/LeanSphincs.sol` of ethereum/lean-sphincs is one function,
`verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes calldata sig) returns (bool)`.
Its body is one assembly block that upstream generates (`evm/gen.py`), with the hash chains and
the tree paths unrolled.

The bytecode here is that contract compiled as upstream's `evm/foundry.toml` says:

- solc 0.8.39, via-IR;
- optimizer with 1,000,000 runs;
- EVM version `cancun`.

The runtime code is 11,918 bytes and the creation code 11,944. They were compiled with solc 0.8.39
and the settings of upstream's `evm/foundry.toml`, the settings `forge build` uses. The sources are those of the commit that
`lakefile.toml` pins for upstream, read from its checkout in `.lake/packages/leansphincs/`;
`LeanSphincs/sources.sha256` has their hashes.

## The model

The model is upstream's specification of the scheme, `formal/Scheme/Spec.lean`, the one its
security proof is about. Its `verify` is a computation that calls a permutation. The theorem runs
it over Keccak-f[1600].

Nothing of upstream is copied. `lakefile.toml` requires upstream's `formal/` package
(`leansphincs`) at the commit of the contract, and the proof imports its modules on Lean 4.36: the
model (`Scheme.Spec`), and the Keccak-f[1600] oracle and `run` that upstream's known-answer tests
use (`Tests.Spec.keccakF`, `Tests.Spec.run`). Building `Tests.Spec` also runs those tests
(`#guard`). Lean 4.36 is the toolchain of both upstream and EquiVM's `lean-4.36` branch.

## How the proof goes

`BytecodeModel.lean` joins four traces. Each composes EquiVM's per-block summaries of the
bytecode.

| Piece | File | What it shows |
|---|---|---|
| Entry (pcs 0–168) | `Entry.lean` | The run reverts when `Call.decode?` is `none`. Otherwise it reaches the body at pc 10855 with the five arguments on the stack. |
| Body (pcs 169–11863) | `Body.lean`, `TraceMain.lean` | From the body's entry, the run returns `Call.output (Call.accepts a)`. |
| Keccak | `KeccakBridge.lean` | The model's Keccak-256 is evmlean's `KEC`. |
| Constructor | `Constructor.lean` | The creation code returns the runtime code. |

The body has a main part and five routines. Each routine has its own trace, stated over what the
memory holds (`memHas`) and the 20 bytes that count in a hash word (`wrep`), and concluding with
the model's value:

| Routine | File | Model counterpart |
|---|---|---|
| `chain` (16 leaves, 120 unrolled steps) | `TraceChain.lean` | `Spec.chain` |
| `wots` (digit sum in lanes, then 40 chains) | `TraceWots.lean`, `Swar.lean` | `Spec.wotsPkFromSig` |
| `fors` (leaf, then 10 levels) | `TraceFors.lean` | one tree of `Spec.forsPkFromSig`: `Spec.climb` over `Spec.forsNode` |
| `path5`, `path20` | `TracePath.lean` | `Spec.climb` over `Spec.treeNode` |
| main: digest, 17 × `fors`, FORS key, 3 layers, verdict | `TraceMain.lean` (`main_spec`) | `Spec.digest`, `Spec.forsPkFromSig`, `Spec.verify` |

`Pure.lean` gives each function of the model that `verify` uses a pure form (`run_verify`), with
the Keccak bridge as the only fact about the permutation. In this pure form, no trace mentions
the oracle.

The contract reads the digest's fields with shifts and masks, where the model uses division and
remainder. It sums the digits in SIMD-within-a-register lanes, where the model sums a list.
`TraceMain.lean` and `Swar.lean` show that each pair agrees.

## Layout

| Path | Content |
|---|---|
| `LeanSphincs/Call.lean` | a call of the verifier according to the model: the statement's definitions |
| `LeanSphincs/BytecodeModel.lean` | `leanSphincsBytecode_model` |
| `LeanSphincs/Constructor.lean` | `leanSphincsCreation_deploys` |
| `LeanSphincs/Spec.lean` | the Stele specification `SteleSpec.contract` |
| `LeanSphincs/Refinement.lean` | `contract_refines`, with `SteleCommon.lean`, `SteleFuns.lean`, `SteleVerify.lean`, `SteleDecode.lean` |
| `LeanSphincs/Entry.lean`, `Body.lean` | the entry code and the body |
| `LeanSphincs/TraceMain.lean`, `TraceWots.lean`, `TraceChain.lean`, `TraceFors.lean`, `TracePath.lean` | one trace per routine |
| `LeanSphincs/Pure.lean`, `KeccakBridge.lean`, `ModelFacts.lean` | the model's side: pure forms, Keccak, list facts |
| `LeanSphincs/Bytes.lean`, `Common.lean`, `HashMem.lean`, `Swar.lean` | contract-independent facts about words, bytes, memory and lane sums |
| `LeanSphincs/BytecodeFacts.lean` | the import point of the bytecode and its block summaries |
| `LeanSphincs/VectorTest.lean`, `vectors/` | the bytecode against the model on 96 test calls |
| `LeanSphincs/HANDOFF.md` | provenance, the audit of the bytecode, and the plan the proof followed |
| `LeanSphincs/Bytecode.lean`, `CreationBytecode.lean`, `Selectors.lean`, `RuntimeBlocks_*.lean`, `CreationBlocks_*.lean` | generated: the bytecode, its disassembly and its block summaries |
| `LeanSphincs/LeanSphincs.report.md` | the bytecode report: blocks, routines, source positions |
| `LeanSphincs/runtime.hex`, `creation.hex`, `LeanSphincs.*.json`, `sources.sha256` | the compiler's artifacts |

## Build

```sh
lake exe cache get                      # Mathlib's compiled files
lake build
```

## Checks

```sh
# The axioms of the three theorems: [propext, Classical.choice, Quot.sound]
printf 'import LeanSphincs.Refinement\n#print axioms LeanSphincs.leanSphincsBytecode_model\n#print axioms LeanSphincs.leanSphincsCreation_deploys\n#print axioms LeanSphincs.SteleProof.contract_refines\n' \
  | lake env lean --stdin
grep -rn "sorry\|^axiom\|native_decide\|bv_decide" LeanSphincs/*.lean   # nothing

(cd LeanSphincs && sha256sum -c sources.sha256)       # the sources and the artifacts are the pinned ones
python3 .lake/packages/EquiVM/scripts/scaffold.py check \
  --dir LeanSphincs --contract LeanSphincs --module LeanSphincs   # the Lean files are the artifacts
lake env lean --run LeanSphincs/VectorTest.lean       # the bytecode against the model, 5 minutes
```

Upstream's known-answer tests of the model (`formal/Tests/`) run in upstream's repository, with
`lake build` in its `formal/`.
