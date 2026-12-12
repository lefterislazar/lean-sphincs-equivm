#!/usr/bin/env python3
"""Writes cases.txt, the calls VectorTest.lean runs.

    python3 LeanSphincs/vectors/select_vectors.py        (from the repository root)

A case is a line `<label> <outcome> <value> <static> <calldata hex>`: the outcome is `true` or
`false` (the call returns that bool) or `revert`, `value` the call value and `static` is 1 for a
call in static mode.

Two sources:

* the vectors of upstream's `evm/test/LeanSphincs.t.sol`: every `check(...)` (a signature of the
  Python reference that verifies) and every `refused(abi.encodeCall(...))` (one that does not).
  Their outcome is upstream's.
* calls derived here from the first `check` vector: malformed calldata, calldata that is unusual
  but well formed, and tampered arguments. Their outcome is the one this script states, from the
  contract's source and its bytecode (HANDOFF.md, section 3).
"""

import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
TEST = os.path.join(HERE, "..", "..", ".lake", "packages", "leansphincs", "evm", "test", "LeanSphincs.t.sol")
SELECTOR = bytes.fromhex("f2fd7e98")
# The parameters of `formal/Scheme/Spec.lean`: hash bytes, FORS trees and height, chains, layers
# (bottom first), message bytes.
N, K, A, V, LAYERS, MSG_LEN = 20, 17, 10, 40, [5, 5, 18], 40
SIG = N + K * (A + 1) * N + sum(4 + V * N + h * N for h in LAYERS)
PADDED = SIG + (-SIG % 32)
WORD = r"0x([0-9a-f]{64})"
ARGS = rf"{WORD}, {WORD}, {WORD}, {WORD},\s*hex\"([0-9a-f]*)\""


def word(x):
    return x.to_bytes(32, "big")


def encode(P, root, m0, m1, sig, offset=160, length=None, gap=b"", tail=None):
    """The calldata of `verify`. The defaults are the ABI encoding; `offset` is the word at 132,
    `gap` goes between the head and the length word, `tail` replaces the padding of the signature."""
    if tail is None:
        tail = bytes(-len(sig) % 32)
    if length is None:
        length = len(sig)
    return SELECTOR + P + root + m0 + m1 + word(offset) + gap + word(length) + sig + tail


def upstream():
    text = open(TEST).read()
    cases = []
    for m in re.finditer(rf'check\("(\w+)", {ARGS}\);', text):
        label, *args = m.groups()
        cases.append((label, "true", [bytes.fromhex(a) for a in args]))
    for m in re.finditer(rf'refused\(abi\.encodeCall\(v\.verify, \({ARGS}\)\), "(\w+): accepted"\);', text):
        *args, label = m.groups()
        cases.append((label, "false", [bytes.fromhex(a) for a in args]))
    return cases


def flip(data, byte, bit=0):
    out = bytearray(data)
    out[byte] ^= 1 << bit
    return bytes(out)


def derived(P, root, m0, m1, sig):
    good = encode(P, root, m0, m1, sig)
    assert len(good) == 196 + PADDED and len(sig) == SIG == 6732
    out = []

    def case(label, outcome, calldata, value=0, static=0):
        out.append((label, outcome, value, static, calldata))

    # the same call, in the other modes
    case("static", "true", good, static=1)
    case("value_1", "revert", good, value=1)
    case("value_1_static", "revert", good, value=1, static=1)
    # the size of the calldata and the selector
    case("empty", "revert", b"")
    case("three_bytes", "revert", good[:3])
    case("selector_only", "revert", good[:4])
    case("head_163", "revert", good[:163])
    case("head_only", "revert", good[:164])
    case("head_and_length", "revert", good[:196])
    case("selector_bit", "revert", flip(good, 3))
    case("selector_zero", "revert", bytes(4) + good[4:])
    # the offset of the signature
    case("offset_0", "revert", encode(P, root, m0, m1, sig, offset=0))
    case("offset_2_64", "revert", encode(P, root, m0, m1, sig, offset=2**64))
    case("offset_2_255", "revert", encode(P, root, m0, m1, sig, offset=2**255))
    case("offset_max", "revert", encode(P, root, m0, m1, sig, offset=2**256 - 1))
    case("offset_past_end", "revert", encode(P, root, m0, m1, sig, offset=len(good) - 35))
    case("offset_192_with_gap", "true", encode(P, root, m0, m1, sig, offset=192, gap=b"\x5a" * 32))
    case("offset_161_with_gap", "true", encode(P, root, m0, m1, sig, offset=161, gap=b"\xff"))
    # the length of the signature and the end of the calldata
    case("length_2_64", "revert", encode(P, root, m0, m1, sig, length=2**64))
    case("length_max", "revert", encode(P, root, m0, m1, sig, length=2**256 - 1))
    case("length_past_end", "revert", encode(P, root, m0, m1, sig, length=PADDED + 1))
    case("length_to_end", "false", encode(P, root, m0, m1, sig, length=PADDED))
    case("length_0", "false", encode(P, root, m0, m1, sig, length=0))
    case(f"length_{SIG - 1}", "false", encode(P, root, m0, m1, sig, length=SIG - 1))
    case(f"length_{SIG + 1}", "false", encode(P, root, m0, m1, sig, length=SIG + 1))
    case("no_padding", "true", encode(P, root, m0, m1, sig, tail=b""))
    case("one_byte_short", "revert", encode(P, root, m0, m1, sig, tail=b"")[:-1])
    case("dirty_padding", "true", encode(P, root, m0, m1, sig, tail=b"\xff" * (PADDED - SIG)))
    case("trailing_bytes", "true", good + b"\xa5" * 100)
    case("signature_one_byte_longer", "false", encode(P, root, m0, m1, sig + b"\x00"))
    case("signature_one_byte_shorter", "false", encode(P, root, m0, m1, sig[:-1]))
    # bytes that must be zero
    case("P_low_byte", "false", flip(good, 4 + 31))
    case(f"P_byte_{N}", "false", flip(good, 4 + N, 7))
    case("root_low_byte", "false", flip(good, 36 + 31))
    case(f"root_byte_{N}", "false", flip(good, 36 + N, 7))
    case("m1_low_byte", "false", flip(good, 100 + 31))
    case(f"m1_byte_{MSG_LEN - 32}", "false", flip(good, 100 + MSG_LEN - 32, 7))
    # the key and the message
    case("P_bit", "false", flip(good, 4))
    case(f"P_byte_{N - 1}", "false", flip(good, 4 + N - 1))
    case("root_bit", "false", flip(good, 36))
    case(f"root_byte_{N - 1}", "false", flip(good, 36 + N - 1))
    case("m0_bit", "false", flip(good, 68))
    case("m0_last_byte", "false", flip(good, 68 + 31))
    case("m1_bit", "false", flip(good, 100))
    case(f"m1_byte_{MSG_LEN - 33}", "false", flip(good, 100 + MSG_LEN - 33))
    # the signature: the randomizer, a FORS secret and a FORS sibling, and in each layer the
    # counter, a chain value and a sibling of the path
    tree = (A + 1) * N
    places = [("R", 0), ("R_last", N - 1), ("fors_secret_0", N),
              (f"fors_sibling_{K - 1}", N + (K - 1) * tree + tree - 8)]
    start = N + K * tree
    for layer, h in enumerate(LAYERS):
        places += [(f"counter_{layer}", start + 3), (f"chain_{layer}", start + 4 + (V - 1) * N),
                   (f"path_{layer}", start + 4 + V * N)]
        start += 4 + V * N + h * N
    assert start == SIG
    places.append(("last_byte", SIG - 1))
    for label, at in places:
        case("sig_" + label, "false", flip(good, 196 + at))
    return out


def main():
    cases = upstream()
    assert len([c for c in cases if c[1] == "true"]) == 10 and len(cases) == 37, len(cases)
    lines = [f"{label} {outcome} 0 0 {encode(*args).hex()}" for label, outcome, args in cases]
    lines += [f"{label} {outcome} {value} {static} {calldata.hex() or '-'}"
              for label, outcome, value, static, calldata in derived(*cases[0][2])]
    assert len({line.split()[0] for line in lines}) == len(lines)
    with open(os.path.join(HERE, "cases.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"{len(lines)} cases: {len(cases)} of upstream, {len(lines) - len(cases)} derived")


if __name__ == "__main__":
    main()
