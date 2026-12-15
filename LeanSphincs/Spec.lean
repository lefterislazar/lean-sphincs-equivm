import Stele.Notation
import Stele.Semantics
import Stele.SolidityLayout
import Stele.SolidityStorage
import Stele.MetaSolidityLayout

/-!
# LeanSphincs: the Stele specification

The verifier of `LeanSphincs.sol` as a Solidity-like Stele contract. The contract's assembly
block unrolls every loop and keeps its state in scratch memory; this spec says the same thing
with loops and byte strings, one internal function per function of the scheme's model
(`formal/Scheme/Spec.lean` of ethereum/lean-sphincs):

| Spec | Model |
|---|---|
| `adrs` | `Spec.adrs`: the 22-byte address, big-endian fields |
| `th` | `Spec.th`: Keccak-256 of `P ‖ address ‖ x`, cut to 20 bytes |
| `chain` | `Spec.chain`, from position `start` to the end (15) |
| `wotsPk` | `Spec.wotsPkFromSig` (with `Spec.digits`); the empty string where the model has `none` |
| `climb` | `Spec.climb` over `Spec.treeNode` (`c = 0`) or `Spec.forsNode` (`c` the FORS tree) |
| `forsRoot`, `forsPk` | `Spec.forsPkFromSig` |
| `verifyLayer` | `Spec.verifyLayer` (with `Spec.position`) |
| `verify` | `Spec.verify` (with `Spec.digest`), behind the ABI's `bytes32` words |

Parameters: hash values of `N = 20` bytes; FORS: 17 trees of height 10; WOTS+C: 40 chains of 16
positions with digits summing to 375; three layers of heights 5, 5 and 20; signatures of 6,772
bytes, laid out as `R (20) ‖ FORS (17 · 220) ‖ layer 0 (904) ‖ layer 1 (904) ‖ layer 2 (1204)`,
a layer being `counter (4) ‖ 40 chain values (800) ‖ its path`.

`verify` takes the public key `P ‖ root` and the 40-byte message `m0 ‖ m1[0:8]` from `bytes32`
words, whose remaining bytes must be zero, as the contract's documentation says.

Stele integers are unbounded: every quantity here stays far below `2^256`, and the casts in
`adrs` (`uint8(layer)`, …) take the low bytes of a field exactly as the model's `be` does.
-/

open Stele Stele.Notation

namespace LeanSphincs.SteleSpec

def contract : ContractDecl := solidity% contract LeanSphincs {
  constructor() { }

  -- The address of FIPS 205 (`ADRSc`): layer, tree, type, key pair and two words.
  -- The types used: 0 a chain step, 1 a WOTS key, 2 a tree node, 3 a FORS tree node,
  -- 4 the FORS roots, 7 the WOTS+C encoding.
  function adrs(
    uint256 layer,
    uint256 tree,
    uint256 typ,
    uint256 keypair,
    uint256 word2,
    uint256 word3
  ) internal returns (bytes memory) {
    return bytes.concat(
      bytes1(uint8(layer)),
      bytes8(uint64(tree)),
      bytes1(uint8(typ)),
      bytes4(uint32(keypair)),
      bytes4(uint32(word2)),
      bytes4(uint32(word3))
    );
  }

  -- The tweakable hash: the first 20 bytes of `keccak256(P ‖ address ‖ x)`.
  function th(
    bytes memory P,
    bytes memory a,
    bytes memory x
  ) internal returns (bytes memory) {
    return bytes(bytes20(keccak256(bytes.concat(P, a, x))));
  }

  -- The chain `i` of a one-time key, from position `start` to its end.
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

  -- The one-time key that `sig` (a counter and 40 chain values) signs `M` under, or the empty
  -- string when the digits of `M` and the counter do not sum to 375.
  function wotsPk(
    bytes memory P,
    uint256 layer,
    uint256 tree,
    uint256 leaf,
    bytes memory M,
    bytes memory sig
  ) internal returns (bytes memory) {
    -- `sig[0:4]` is the counter. `h / 2 ** (252 - 4 * i) % 16` is digit `i` of `h`: 4 bits
    -- each, digit 0 in the highest bits.
    bytes memory e = adrs(layer, tree, 7, leaf, 0, 0);
    uint256 h = uint256(keccak256(bytes.concat(P, e, M, sig[0:4])));
    uint256 sum = 0;
    for (uint256 i = 0; i < 40; i++) {
      sum = sum + h / 2 ** (252 - 4 * i) % 16;
    }
    if (sum != 375) {
      return "";
    }

    -- Chain `i` starts from the 20-byte value `sig[4 + 20 * i : 24 + 20 * i]` at its digit.
    bytes memory ends = "";
    for (uint256 i = 0; i < 40; i++) {
      bytes memory tip = chain(
        P,
        layer,
        tree,
        leaf,
        i,
        sig[4 + 20 * i : 24 + 20 * i],
        h / 2 ** (252 - 4 * i) % 16
      );
      ends = bytes.concat(ends, tip);
    }

    bytes memory k = adrs(layer, tree, 1, leaf, 0, 0);
    bytes memory pk = th(P, k, ends);
    return pk;
  }

  -- The root above `value`, the node `index` at the bottom of a tree, from its siblings `path`.
  -- The node at height `z` and offset `i` has the address `(layer, tree, typ, kp, z,
  -- c · 2^(height - z) + i)`: `c = 0` in the hypertree, the FORS tree's number in FORS.
  function climb(
    bytes memory P,
    uint256 layer,
    uint256 tree,
    uint256 typ,
    uint256 kp,
    uint256 c,
    bytes memory value,
    uint256 index,
    bytes memory path
  ) internal returns (bytes memory) {
    uint256 height = path.length / 20;
    for (uint256 z = 0; z < height; z++) {
      bytes memory sibling = path[20 * z : 20 * z + 20];
      bytes memory a = adrs(
        layer,
        tree,
        typ,
        kp,
        z + 1,
        c * 2 ** (height - z - 1) + index / 2 ** (z + 1)
      );
      -- Bit `z` of `index` is 0 when the node is a left child.
      bytes memory pair = index / 2 ** z % 2 == 0
        ? bytes.concat(value, sibling)
        : bytes.concat(sibling, value);
      bytes memory value = th(P, a, pair);
    }
    return value;
  }

  -- The root of FORS tree `c`, whose secret `s` and path are `opening`.
  function forsRoot(
    bytes memory P,
    uint256 tree,
    uint256 leaf,
    uint256 s,
    bytes memory opening,
    uint256 c
  ) internal returns (bytes memory) {
    -- `opening[0:20]` is the secret and `opening[20:220]` its 10 siblings. `c * 1024 + s` is
    -- the secret's position across the 17 trees of 1,024 leaves.
    bytes memory a = adrs(0, tree, 3, leaf, 0, c * 1024 + s);
    bytes memory h = th(P, a, opening[0:20]);
    bytes memory root = climb(P, 0, tree, 3, leaf, c, h, s, opening[20:220]);
    return root;
  }

  -- The FORS key of the leaf `(tree, leaf)`; the 17 indices are the 10-bit fields of `bits`.
  function forsPk(
    bytes memory P,
    uint256 tree,
    uint256 leaf,
    uint256 bits,
    bytes memory sig
  ) internal returns (bytes memory) {
    -- `bits / 2 ** (166 - 10 * c) % 1024` is index `c`: 10 bits each, index 0 in the highest
    -- bits. `sig[220 * c : 220 * c + 220]` is the opening of tree `c`.
    bytes memory roots = "";
    for (uint256 c = 0; c < 17; c++) {
      bytes memory root = forsRoot(
        P,
        tree,
        leaf,
        bits / 2 ** (166 - 10 * c) % 1024,
        sig[220 * c : 220 * c + 220],
        c
      );
      roots = bytes.concat(roots, root);
    }
    bytes memory a = adrs(0, tree, 4, leaf, 0, 0);
    bytes memory pk = th(P, a, roots);
    return pk;
  }

  -- The root of the tree of `layer` that the layer's signature reaches from `M`, or the empty
  -- string. The layers below have heights 5 and 5, and the height of this one is its path's.
  function verifyLayer(
    bytes memory P,
    uint256 index,
    uint256 layer,
    bytes memory M,
    bytes memory sig
  ) internal returns (bytes memory) {
    -- `sig[0:804]` is the counter and the 40 chain values (4 + 40 · 20 bytes); the rest is the
    -- path, 20 bytes per level.
    uint256 height = (sig.length - 804) / 20;
    uint256 e = index / 2 ** (5 * layer);
    uint256 tree = e / 2 ** height;
    uint256 leaf = e % 2 ** height;
    bytes memory pk = wotsPk(P, layer, tree, leaf, M, sig[0:804]);
    if (pk.length == 0) {
      return pk;
    }
    bytes memory root = climb(P, layer, tree, 2, 0, 0, pk, leaf, sig[804:sig.length]);
    return root;
  }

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
}

/-- The ABI of the bytecode: solc 0.8's calldata decoder, `sig` left in the calldata. -/
def config : Config :=
  { storageBackend := solidityStorage! [([] : List StructDecl)] [contract.storage]
    externalABI := defaultExternalCallABI.withMode (.solc08Calldata [])
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

end LeanSphincs.SteleSpec
