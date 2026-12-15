# leanSPHINCS verifier: a readable specification, proved against the bytecode

The EVM verifier of [leanSPHINCS](https://github.com/ethereum/lean-sphincs),
`evm/src/LeanSphincs.sol`, is one generated assembly block of about 680 lines: every hash chain
and tree path unrolled, every value kept at a fixed offset of scratch memory. It is written to be
cheap, not to be read.

This repository gives a version of it that is written to be read:
[`LeanSphincs/Spec.lean`](LeanSphincs/Spec.lean), about 130 lines of Solidity-like code in
[EquiVM](https://github.com/argotorg/EquiVM)'s Stele language. It has loops, byte strings and one
internal function per step of the scheme. A machine-checked proof shows that the deployed
bytecode refines it: every message to the contract ends as the specification says it does.

Underneath, the repository also proves that the bytecode computes upstream's Lean model of the
scheme (`formal/Scheme/Spec.lean`, the one its security proof is about): the runtime
code returns the model's verdict on every call it does not reject, and the creation code deploys
exactly that runtime code. The refinement is proved through this result, and each function of
the readable specification is proved equal to its counterpart in the model.

**Status: proved.** The three theorems have no `sorry` and no axiom beyond Lean's three
(`propext`, `Classical.choice`, `Quot.sound`), and their proofs use no `native_decide` and no
`bv_decide`. Writing them found no input on which the bytecode, the specification and the
scheme's model differ.

## The specification

`SteleSpec.contract` is a contract with a constructor and one external function, `verify`, built
from eight internal functions:

| Function | What it computes | Function of the model (`formal/Scheme/Spec.lean`) |
|---|---|---|
| `adrs` | the 22-byte hash address: layer, tree, type, key pair and two words | `Spec.adrs` |
| `th` | the tweakable hash: the first 20 bytes of `keccak256(P ‖ address ‖ x)` | `Spec.th` |
| `chain` | a WOTS chain, from position `start` to its end | `Spec.chain` |
| `wotsPk` | the one-time public key a WOTS+C signature gives, or `""` when its digits do not sum to 375 | `Spec.wotsPkFromSig` |
| `climb` | the root above a leaf, from its authentication path | `Spec.climb` |
| `forsRoot`, `forsPk` | the root of one FORS tree, and the FORS public key of 17 of them | `Spec.forsPkFromSig` |
| `verifyLayer` | the root a layer of the hypertree reaches, or `""` | `Spec.verifyLayer` |
| `verify` | the verdict for a public key, a 40-byte message and a signature | `Spec.verify` |

Where the contract unrolls a chain into 15 inlined hashes, the specification has a loop:

```solidity
function chain(
  bytes memory P,
  uint256 layer,
  uint256 tree,
  uint256 leaf,
  uint256 i,
  bytes memory value,
  uint256 start
) internal returns (bytes memory) {
  for (uint256 j = start; j < 15; j++) {
    bytes memory a = adrs(layer, tree, 0, leaf, i, j);
    bytes memory value = th(P, a, value);
  }
  return value;
}
```

`verify` itself checks the bytes of the ABI words that must be zero and the signature's length,
computes the digest, and then walks the scheme from the bottom up: FORS, then the three layers of
the hypertree, then a comparison with the root.

```solidity
function verify(
  bytes32 P,
  bytes32 root,
  bytes32 m0,
  bytes32 m1,
  bytes calldata sig
) external returns (bool) {
  -- `P` and `root` hold 20 bytes and `m1` holds 8: their low 12, 12 and 24 bytes must be zero.
  if (uint256(P) % 2 ** 96 != 0
      || uint256(root) % 2 ** 96 != 0
      || uint256(m1) % 2 ** 192 != 0) {
    return false;
  }
  if (sig.length != 6772) {
    return false;
  }

  bytes memory Pk = bytes(bytes20(P));
  uint256 d = uint256(keccak256(bytes.concat(
    sig[0:20],                       -- R
    Pk,                              -- P
    bytes20(root),                   -- root
    "\x00\x12leanSPHINCS:160-v1",    -- FIPS 205's framing: 0x00, context length, context
    m0,                              -- the message: 32 bytes
    bytes8(m1)                       -- and 8 more
  )));

  -- `index` is a leaf of the hypertree: 25 bits of `d` pick the tree of the bottom layer and
  -- 5 bits the leaf in it. `d / 2 ** 80` holds the 17 FORS indices.
  uint256 index = d / 2 ** 48 % 2 ** 25 * 32 + d / 2 ** 40 % 32;

  -- After `R`, the signature holds FORS at 20 and layers 0, 1 and 2 at 3760, 4664 and 5568.
  bytes memory M = forsPk(Pk, index / 32, index % 32, d / 2 ** 80, sig[20:3760]);
  bytes memory M = verifyLayer(Pk, index, 0, M, sig[3760:4664]);
  if (M.length == 0) {
    return false;
  }
  bytes memory M = verifyLayer(Pk, index, 1, M, sig[4664:5568]);
  if (M.length == 0) {
    return false;
  }
  bytes memory M = verifyLayer(Pk, index, 2, M, sig[5568:6772]);
  return M == bytes(bytes20(root));
}
```

The specification's configuration (`SteleSpec.config`) also fixes the contract's interface:
arguments are decoded as solc 0.8 decodes calldata, so malformed calldata reverts, and the
constructor rejects value.

## What is proved

```lean
theorem contract_refines :
    contractRefinement SteleSpec.config leanSphincsCreationBytecode SteleSpec.contract
```

`contractRefinement` is EquiVM's notion of refinement, at every supported fork.
The contract deployed from the pinned creation code, given any message in any world state with
any amount of gas, either runs out of gas or ends as a run of the specification does:

- on success, with the same return data and the same accounts;
- with a revert, when the specification reverts, finds no function for the selector, or cannot
  decode the arguments.

The theorem gives no gas bound: it says what the code computes when it finishes, not that a given
gas limit is enough.

Neither the statement nor the specification mentions memory offsets, unrolled code or the
contract's assembly. To know what the bytecode does, it is enough to read `Spec.lean`.

### The specification is the scheme's model

Each internal function of the specification is proved to return what the corresponding function
of upstream's model returns, through the model's pure forms of `Pure.lean` (`SteleFuns.lean`,
`SteleVerify.lean`: `chain_returns`,
`wotsPk_returns`, `climb_returns`, `forsPk_returns`, `verifyLayer_returns`, `verify_runs`). The
model is the one upstream's security proof is about, so the specification is also a readable,
executable account of that model, with the bytes the EVM sees.

### How it is proved

The refinement is proved through the model, using two theorems about the bytecode that this
repository proved first.

```lean
theorem leanSphincsBytecode_model {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanSphincsBytecode) (hsize : I.calldata.size < UInt256.size) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      match Call.call I.weiValue.toNat I.calldata with
      | some b => ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') (Call.output b))
      | none => ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o)

theorem leanSphincsCreation_deploys {σ σ₀ A I} {g : UInt256} {tail : ByteArray}
    (hcode : I.code = leanSphincsCreationBytecode ++ tail) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      if I.weiValue = UInt256.ofNat 0 then
        ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') leanSphincsBytecode)
      else ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o)
```

- `leanSphincsBytecode_model`: executed by evmlean's `Ξ`, the runtime code runs out of gas,
  reverts exactly when `Call.call` is `none` (the calldata is not a call of `verify` as
  `Call.decode?` reads it, or the message carries value), or returns the ABI `bool` of
  `Call.accepts`, the model's verdict, leaving the accounts unchanged.
- `leanSphincsCreation_deploys`: followed by any bytes, the creation code runs out of gas, returns
  exactly the runtime code, or reverts if it is sent value.

`Refinement.lean` then shows that the specification computes the same thing as `Call.call`:

- its decoder accepts the calldata exactly where `Call.decode?` does (`SteleDecode.lean`);
- each internal function returns the model's value (`SteleFuns.lean`);
- `verify`'s body returns `Call.accepts` and reverts on value (`SteleVerify.lean`).

## What is trusted

For `contract_refines`:

- **Lean's kernel** and the three axioms above;
- **evmlean's semantics of the EVM** (`Ξ` and the instructions it runs);
- **Stele's semantics** and EquiVM's definition of `contractRefinement`, including its model of
  solc 0.8's calldata decoder;
- **the specification**, `Spec.lean`;
- **the bytecode**, `Bytecode.lean` and `CreationBytecode.lean`, generated from the compiler's
  output. The checks below tie these to the pinned sources.

`Call.lean` and upstream's model are not part of this statement: the proof goes through them, but
a reader of `contract_refines` needs only the specification. They are the statement of the two
bytecode theorems, together with upstream's `Tests.Spec.run`, which runs the model over
Keccak-f[1600] and which `Call.lean` imports from upstream's tests.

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
security proof is about. Its `verify` is a computation that calls a permutation. The bytecode
theorem runs it over Keccak-f[1600].

## How the bytecode proof goes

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
| `LeanSphincs/Spec.lean` | the specification, `SteleSpec.contract` and `SteleSpec.config` |
| `LeanSphincs/Refinement.lean` | `contract_refines`, with `SteleCommon.lean`, `SteleFuns.lean`, `SteleVerify.lean`, `SteleDecode.lean` |
| `LeanSphincs/Call.lean` | a call of the verifier according to the model: the definitions of the bytecode theorems' statement |
| `LeanSphincs/BytecodeModel.lean` | `leanSphincsBytecode_model` |
| `LeanSphincs/Constructor.lean` | `leanSphincsCreation_deploys` |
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

