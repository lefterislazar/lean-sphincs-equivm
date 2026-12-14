# LeanSphincs — hand-off from the scaffolding session

> **The proof is finished.** Every stub of section 1 is proved, and both theorems depend only
> on `propext`, `Classical.choice` and `Quot.sound`. The proof found no mismatch between the
> bytecode and the model. `README.md` says what is established and how the proof is organized.
> This file is the hand-off as the scaffolding session wrote it, kept for its provenance (section
> 2), its audit of the entry code (section 3) and its map of the body (section 4).

The EVM verifier of [leanSPHINCS](https://github.com/ethereum/lean-sphincs), against the scheme
as that repository specifies it in Lean. Scaffolded along `Misc/scaffold-prompt.md` of EquiVM
(`.lake/packages/EquiVM/Misc/`); the proving session follows `Misc/prompt.md`. The target is not
the one of those prompts, and section 7 lists what that changes.

## 1. What is to be proved

```lean
theorem leanSphincsBytecode_model {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanSphincsBytecode) (hsize : I.calldata.size < UInt256.size) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      match Call.call I.weiValue.toNat I.calldata with
      | some b => ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') (Call.output b))
      | none => ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o)
```

`Call.call` (`Call.lean`) is the model's account of a message: `none` where the calldata is not
a call of `verify` or the message has value, and otherwise the `bool` of
`leanSphincs.Spec.verify`, upstream's specification, run over Keccak-f[1600]. There is no Stele
specification and no refinement statement: the theorem relates the EVM to the model directly.

`BytecodeModel.lean` proves it from these stubs, the only `sorry`s of the repository at hand-off (all now proved):

| Stub | File | Content |
|---|---|---|
| `trace_entry_revert`, `trace_entry` | `Entry.lean` | pcs 0 to 168: the run reverts, or reaches the body with the arguments on the stack, as `Call.decode?` says |
| `trace_body` | `Body.lean` | pcs 169 to 11863: from the body's entry, `RETURN` of `Call.output (Call.accepts a)` |
| `digestBytes_keccak256`, `run_keccak256` | `KeccakBridge.lean` | the model's Keccak-256 is evmlean's `KEC` |
| `leanSphincsCreation_deploys` | `Constructor.lean` | the creation code returns the runtime code |

`trace_body` is the proof. The others are small: section 6 has an order.

## 2. Provenance and compiler settings

| | |
|---|---|
| Contract | `evm/src/LeanSphincs.sol` of `ethereum/lean-sphincs` at `b8baf1bfaf5037632236cad4cb3479dfc36985fb` (pull request 90, branch `sphincs-160`, as merged into `main`) |
| Compiler | solc 0.8.39+commit.ce47f2c8, via-IR, optimizer on with 1,000,000 runs, EVM version `cancun`, metadata hash `ipfs`: the settings of upstream's `evm/foundry.toml` |
| Runtime code | 11,918 bytes: 11,865 executable (the last is `INVALID`, unreachable) and 53 of metadata |
| Creation code | 11,944 bytes: 26, then the runtime code |
| Model | `formal/Scheme/Spec.lean` of the same commit, required as upstream's `formal/` package (`leansphincs`, pinned in `lakefile.toml`) |

Both codes were compiled with solc 0.8.39 and the settings of upstream's `evm/foundry.toml`, which
are those of `forge build`. The first version of this proof, at upstream's
`d5038096`, checked them against `forge build`; forge was not run again for pull request 90.
The pinned sources are under
`.lake/packages/leansphincs/`, the checkout of upstream that `lakefile.toml` pins (after
`lake build` or `lake update`); `sources.sha256` has their hashes.

The compiler's artifacts (`runtime.hex`, `creation.hex`, `LeanSphincs.*.json`) are committed and
not regenerated: the scaffold's `compile` is not used here, as it expects the sources under
`LeanSphincs/`. The sources and the artifacts are checked against their hashes, once
`lake update` has fetched upstream:

```sh
(cd LeanSphincs && sha256sum -c sources.sha256)     # 8 OK lines: the 2 sources and the 6 artifacts
```

The Lean files are generated from the artifacts by the scaffold:

```sh
S=.lake/packages/EquiVM/scripts
python3 $S/scaffold.py lean   --dir LeanSphincs --contract LeanSphincs --module LeanSphincs
python3 $S/scaffold.py blocks --dir LeanSphincs --contract LeanSphincs --module LeanSphincs
python3 $S/scaffold.py check  --dir LeanSphincs --contract LeanSphincs --module LeanSphincs  # 10 ok lines
python3 $S/bytecode_report.py LeanSphincs --name LeanSphincs --output LeanSphincs/LeanSphincs.report.md
```

To recompile, use solc 0.8.39 on upstream's `evm/src/LeanSphincs.sol` with the settings above.
The `ipfs` metadata hash matters: without a metadata hash the compiler gives a
runtime code 41 bytes shorter than upstream's.

## 3. The entry code and `Call.decode?`

`Call.decode?` is written from pcs 0 to 168, block by block:

| pc | Bytecode | Reverts when |
|---|---|---|
| 0 | `mstore(0x40, 0x80)`; `calldatasize > 3` | the calldata has fewer than 4 bytes (pc 13) |
| 16 | `shr(224, calldataload(0)) == 0xf2fd7e98` | another selector (pc 32) |
| 35 | `callvalue` | the message has value |
| 41 | `slt(calldatasize - 4, 160)` | fewer than 164 bytes, or `calldatasize - 4 ≥ 2^255` |
| 83 | loads `off` (132), `P` (4), `m1` (100), `m0` (68), `root` (36); `off > 2^64 - 1` | the offset is `2^64` or more |
| 113 | `iszero(slt(off + 35, calldatasize))` | `off + 35 ≥ calldatasize`, or `calldatasize ≥ 2^255` |
| 124 | `len := calldataload(off + 4)`; `len > 2^64 - 1` | the length is `2^64` or more |
| 145 | `off + len + 36 > calldatasize` | the signature runs past the calldata |
| 157 | jumps to 10855 with `P, root, m0, m1, off + 36, len` on the stack, top first | |

Every revert is `revert(0, 0)` (pcs 13, 32 and 165). What follows from this, and is in
`Call.decode?`:

- **Signed size checks.** The two `slt` read the size of the calldata as a signed word, so a
  size from `2^255` reverts. `hsize` allows such sizes, hence the conjunct `cd.size < 2 ^ 255`.
- **The offset is not checked to be 160**, and nothing asks that the signature end where the
  calldata does: a signature placed further on, or followed by other bytes, is decoded. The
  vectors `offset_192_with_gap`, `offset_161_with_gap`, `no_padding`, `dirty_padding` and
  `trailing_bytes` return `true`.
- **Static mode is not checked**: the contract writes no state.

The body then returns `false`, without reverting, for a signature of another length than 6,772
(pc 10855), and for a signature whose digits on some layer do not sum to 375 (pc 6641), both
through pc 9090 (`mstore(0, 0) return(0, 32)`). Its last block (pc 11843) returns

```
and(eq(and(h, 0xff…ff0000…00), root), iszero(or(shl(160, P), shl(64, m1))))
```

which is where `Call.accepts` takes its three zero checks from: the 12 low bytes of `root`
because the computed root, masked to 20 bytes, is compared with the whole word, those of `P`
and the 24 low bytes of `m1` by the two shifts.

## 4. The body: routines, conventions, memory

The assembly block has five Yul functions and a main part. solc keeps them as routines: the
arguments are on the stack in order, the first on top, the return address under them, and a
routine returns with `SWAP1 JUMP`, its result in place of them.

| pcs | Routine | Stack at entry, top first | Summaries | Calls |
|---|---|---|---|---|
| 169–884 | `fors(t, base, p)` | `t, base, p, ret` | 169, 352, 509, 661, 851 (`RuntimeBlocks_002`) | 17, from main |
| 885–6640 | `chain(d, v)` | `d, v, ret` | 39 (`_002` to `_004`) | 40, from `wots` |
| 6641–9089 | `wots(M, p, base)` | `M, p, base, ret` | 42 (`_004` to `_007`) | 3, from main |
| 9090–9097 | return `false` | any | 9090 (`_007`) | jumped to from 6641 and 10855 |
| 9098–9447 | `path5(h0, e, p, base)` | `h0, e, p, base, ret` | 9098, 9284, 9437 (`_007`) | 2, from main |
| 9448–10854 | `path20(h0, e, p, base)` | `h0, e, p, base, ret` | 9 (`_007`) | 1, from main |
| 10855–11863 | main | `P, root, m0, m1, sig.offset, sig.length` | 26 (`_007` to `_009`) | |

A summary is one basic block, or a segment of a long one (the generator splits them); the names
are `leanSphincs_block_<pc>`, with `_taken` and `_fallthrough` at a `JUMPI`, and
`RuntimeBlocks.index` lists them with their pcs. A summary that ends in a return jump takes
`hvalid : (D_J leanSphincsBytecode 0).contains ret = true`, which `leanSphincsJumpdest`
(`BytecodeFacts.lean`) proves for a literal return address.

- **`chain`** is a tree of comparisons of the digit `d` (its top 4 bits) with 16 leaves; the
  leaf of digit `x` runs the `15 - x` steps from position `x`, each step written out with its
  position as a constant. Digit 15 is pc 1002, which returns `v` and writes nothing. The 16
  leaves are 120 steps in all, of one shape: `mstore(0x29, j << 248) mstore(0x2a, v)
  v := keccak256(0, 0x3e)`.
- **`wots`** hashes the digits (pc 6641), sums them in lanes, and jumps to 9090 if the sum is
  not 375. Then 40 calls of `chain`, which return to 6840, 6896, …, 9026 and 9077; each of these
  blocks stores the chain's end 20 bytes after the one before, from `0x8a`, and pc 9077 then
  hashes the `0x34a` bytes from `0x60` and returns.
- **`fors`, `path5`, `path20`** are 11, 5 and 20 levels of one shape (the value on the left or
  on the right by the low bit of the index, the sibling copied from the calldata).
- **main**: the digest (pc 10869), 17 calls of `fors` (which return to 11172, 11198, …, 11585
  and 11604), the hash of the FORS roots and the first `wots` (11604), then `path5` (11625), `wots` (11647),
  `path5` (11751), `wots` (11773), `path20` (11828) and the result (11843).

**Memory.** The body uses memory from 0 without allocating; the docstring of `verifier_source`
in upstream's `evm/gen.py` states the layout and why each write is safe,
and is the text to formalize. In short: `P` at `0x00`, the 22-byte address at `0x14` (written as
the low bytes of a word at `0x0a`, or by its bytes at `0x25` and `0x29`), the payload at `0x2a`;
a chain step or a FORS leaf hashes `0x3e` bytes from 0, a node `0x52`. From `0x60` there is one
buffer, the input of the FORS key and then of each one-time key. A hash value is kept as a
32-byte word of which 20 bytes count, and the invariant every trace needs is that the 12 bytes
after them never enter a hash: they are overwritten first, or lie past the hashed length.

**The model's side.** In the model these are `Spec.forsPkFromSig` (with `forsNode`, `climb`),
`Spec.chain`, `Spec.wotsPkFromSig` (with `digits`), `Spec.climb` over `Spec.treeNode`,
`Spec.digest` and `Spec.position`, all of `formal/Scheme/Spec.lean`; `Spec.adrs` is the address
and `Spec.th` the hash of `P`, an address and a payload. The contract takes the digest's fields
by shifts and masks where the model divides and takes remainders, and sums the digits in lanes
where the model sums a list.

## 5. Differential run

There is no Stele specification, so `stele-difftest` does not apply. `VectorTest.lean` runs the
bytecode in evmlean against `Call.call`:

```sh
lake env lean --run LeanSphincs/VectorTest.lean     # about 5 minutes
```

```
LeanSphincs vectors (LeanSphincs/vectors/cases.txt): 96 cases, 96 pass (16 return true, 61 return false, 19 revert), 0 fail
```

37 cases are upstream's (`evm/test/LeanSphincs.t.sol`: 10 signatures of the Python reference
that verify and 27 that do not). 59 are derived in `vectors/select_vectors.py` from the first: the other
call modes, calldata sizes, selectors, offsets and lengths around each check of section 3, the
bytes that must be zero, and a bit of the key, of the message and of each part of the signature.
A case passes when the EVM run, the model and the outcome the case states agree; on a successful
run the accounts are compared too.

Upstream's own known-answer tests of the model (`formal/Tests/`) are built in upstream's repository:
here EquiVM's `Tests` library claims every module under `Tests`, so they cannot be built or imported.

## 6. For the proving session

**Order.** `trace_entry_revert` and `trace_entry` first (the dispatch skeleton of
`Misc/prompt.md`, Phase 1): they compose the 20 summaries of `RuntimeBlocks_001.lean` and are
word arithmetic on `Call.decode?`. Then `leanSphincsCreation_deploys`. Then the body, routines
before their callers: `chain`, then `wots`; `fors`; `path5` and `path20`; main.
`KeccakBridge.lean` is independent of all of them.

**The model run over Keccak-f.** `Call.run x` is `Id.run (simulateQ Call.keccakF x)`. VCVio has
`simulateQ_pure`, `simulateQ_bind`, `simulateQ_map`, `simulateQ_ite` and `simulateQ_list_mapM`
(`VCVio/OracleComp/SimSemantics/SimulateQ.lean`); `foldlM` has no lemma there. A first file
should give each function of `Spec.lean` that `verify` uses a pure form, `run (f …) = f' …`,
with `run_keccak256` as the only fact about the permutation, so that no trace mentions
`simulateQ`.

**The Keccak bridge.** `Keccak.keccak256With` (the model) and evmlean's `referenceHash` are both
sponges on `Vector UInt64 25`; evmlean proves `hash_eq_referenceHash`, and `KEC` is `hash`. The
permutations differ in form (`Keccak.round` builds vectors with `Vector.ofFn`, evmlean's `round`
is `for` loops over `Vector.set`), and so do the padding and the reading of a block. Several
helpers of evmlean's file are `private`. The `#guard` of `KeccakBridge.lean` checks both
statements on 15 lengths around the block boundaries.

**One lemma per shape.** The code is unrolled but generated: 120 chain steps, 35 tree levels
(10, 5 and 20) and 40 + 17 stores of a routine's result are instances of a few shapes. The summaries are per
block, so the instances have to be stated over them; a lemma for a shape, parametric in the
position and the memory, is what keeps `trace_body` from being 11,000 bytes of case analysis.
The memory terms of the long segments (`leanSphincs_block_169_memory` and the like) are deep
chains of writes; `Reasoning/MemCascade.lean` is the library's tool for them.

**No gas bound** (`noGasBound` in the prompt's terms). Every memory offset is a constant, the
highest write ending at `0x3b6`, and every calldata offset is `sig.offset` plus a constant below
6,772 with `sig.offset < 2^64 + 36`, so no address arithmetic can wrap. Past the entry code,
every `calldataload` and `calldatacopy` reads inside the signature, which `Call.decode?` places
inside the calldata; a `calldataload` of a 20-byte value also reads the 12 bytes after it,
which are the next bytes of the signature and are never hashed.

**Trusted base.** Nothing is assumed: no axiom, no `Trusted.lean`. The accepted axioms are those
of `Misc/prompt.md`, section 2.

## 7. What differs from `Misc/prompt.md`

- **The target** is `leanSphincsBytecode_model` (section 1), not `contractRefinement` or
  `runtimeRefinement`. There is no `Spec.lean`, `SpecSyntax.lean`, `Common.lean`, `Storage.lean`
  or `Correct.lean`, and no selector theorem to add; the steps that are about the Stele source
  (ABI decode facts through `config.externalABI`, source body, the `reEquiv…` glue) do not
  apply. Phase 2, step 4 (EVM reachability) is the work.
- **Files**: `Entry.lean` is the dispatch, `Body.lean` the one function, `Constructor.lean` the
  constructor, `BytecodeModel.lean` the top level, already proved from them. Add trace files per
  routine; keep each under 2,000 lines.
- **The model is not to be edited**: it is upstream's `formal/` package at the pinned commit, and
  `Call.lean` is the statement. If the bytecode turns out to differ from
  `Call.call` on some input, that is a finding to report, not a definition to adjust.
- **Do not recompile without the `ipfs` metadata hash** (section 2).

The proof of the leanXMSS verifier
([lefterislazar/leanxmss-equivm](https://github.com/lefterislazar/leanxmss-equivm), files
`Trace*.lean`, `Swar.lean`, `Bytes.lean`) is the nearest finished example: a hash-based verifier
proved against a model over block summaries, with the same kinds of step (chains, a digit sum in
lanes, a tree path, a fixed memory layout). It is a reading reference, as the prompt says of
`Examples/`.
