# The model, ported to Lean 4.29

The files of `formal/` of [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) that
define the scheme, under their upstream module names. Upstream is on Lean 4.36 and EquiVM on
Lean 4.29; this directory stands in for a dependency on upstream until EquiVM moves.

| Here | Upstream | Content |
|---|---|---|
| `Scheme/Spec.lean` | `formal/Scheme/Spec.lean` | leanSPHINCS: key generation, signing, `verify` |
| `Scheme/Keccak.lean` | `formal/Scheme/Keccak.lean` | Keccak-f[1600] and Keccak-256 |
| `Scheme/Shake.lean` | `formal/Scheme/Shake.lean` | SHAKE256 |
| `Model/RandomPermutationModel.lean` | `formal/Model/RandomPermutationModel.lean` | the oracles of the model |
| `Model/SignatureScheme.lean` | `formal/Model/SignatureScheme.lean` | the syntax of a signature scheme |
| `ModelTests/Vectors.lean` | `formal/Tests/Vectors.lean` | known answers of Keccak-256 and SHAKE256 |
| `ModelTests/Spec.lean` | `formal/Tests/Spec.lean` | the scheme on vectors of the Python reference |

Nothing else of upstream's `formal/` is here: not its statements, and not its security proof.

## What differs from upstream

`port.py` writes every file here from the pinned upstream copy ([upstream/](upstream/), at the
commit of `upstream/COMMIT`), and `python3 formal/port.py --check` fails if a
file was edited by hand. The edits it makes:

- **No module system.** `module`, `public import` and `@[expose] public section` are removed from
  the five model files. The VCVio revision for Lean 4.29 is not built as modules, and a module can
  only import modules.
- **VCVio's module paths**, in `Model/RandomPermutationModel.lean`: four imports have another
  path in the older revision, and two (`EvalDist.ProbabilityBounds`, `EvalDist.Monad.UniformTable`)
  do not exist there and are dropped; the file uses nothing of them.
- **One definition**, `uniformAvoiding` in `Model/RandomPermutationModel.lean`: the sampler of
  the subtype is `SampleableType.ofFintype {y // y ∉ excludedPoints}` where upstream has
  `SampleableType.subtype S (· ∉ excludedPoints)`, which the older VCVio lacks. Both sample the
  subtype uniformly. Only the lazily sampled permutation uses it; the scheme does not.
- **The tests' module names**: `Tests.Vectors` and `Tests.Spec` are `ModelTests.Vectors` and
  `ModelTests.Spec` here (EquiVM has a `Tests` library); their namespaces are upstream's.

`Scheme/Spec.lean`, `Scheme/Keccak.lean` and `Scheme/Shake.lean` differ from upstream in their
first lines only (`diff` shows 8, 8 and 6 lines).

VCVio is pinned in `lakefile.toml` at `2098674d`, its last revision for Lean 4.29, which pins
the Mathlib revision EquiVM does. Upstream pins `f1e63c78`, for Lean 4.36.

## Check

`lake build Formal` builds the model and runs upstream's `#guard`s on it: the known answers of
Keccak-256 and SHAKE256, and key generation, signing and verification on the vectors of the
Python reference.

## When EquiVM is on upstream's toolchain

Delete this directory and the `Formal` library, require upstream's `formal` package and its
VCVio revision in `lakefile.toml`, and build. The proof imports `Scheme.Spec` and uses the names
of upstream; `LeanSphincs/Call.lean` has its own copy of `keccakF` and `run`, which upstream
defines in its tests.
