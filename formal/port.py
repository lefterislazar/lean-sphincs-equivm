#!/usr/bin/env python3
"""The files of this directory, from upstream's.

    python3 formal/port.py            writes them
    python3 formal/port.py --check    fails if a file here differs from what this script writes

The source is the pinned copy of files of `formal/` of ethereum/lean-sphincs (`formal/upstream/`, at
the commit of `formal/upstream/COMMIT`).
Every edit a file gets is in this script; README.md says why each is needed.
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
UPSTREAM = os.path.join(HERE, "upstream")

# upstream path -> path here
FILES = {
    "Model/RandomPermutationModel.lean": "Model/RandomPermutationModel.lean",
    "Model/SignatureScheme.lean": "Model/SignatureScheme.lean",
    "Scheme/Keccak.lean": "Scheme/Keccak.lean",
    "Scheme/Shake.lean": "Scheme/Shake.lean",
    "Scheme/Spec.lean": "Scheme/Spec.lean",
    "Tests/Vectors.lean": "ModelTests/Vectors.lean",
    "Tests/Spec.lean": "ModelTests/Spec.lean",
}

# The imports of Model/RandomPermutationModel.lean, by the paths of the VCVio revision for Lean 4.29.
VCVIO_IMPORTS = {
    "VCVio.OracleComp.QueryTracking.RandomOracle.Simulation": "VCVio.OracleComp.QueryTracking.RandomOracle.Simulation",
    "VCVio.OracleComp.Constructions.SampleableType.Measure": "VCVio.OracleComp.Constructions.SampleableType",
    "VCVio.OracleComp.QueryTracking.QueryBound.Basic": "VCVio.OracleComp.QueryTracking.QueryBound",
    "VCVio.OracleComp.SimSemantics.StateT.StateProjection": "VCVio.OracleComp.SimSemantics.StateT.StateProjection",
    "VCVio.EvalDist.ProbabilityBounds": None,             # no such module; nothing of it is used
    "VCVio.OracleComp.QueryTracking.LoggingOracle.Core": "VCVio.OracleComp.QueryTracking.LoggingOracle",
    "VCVio.OracleComp.QueryTracking.WriterCost": "VCVio.OracleComp.QueryTracking.WriterCost",
    "VCVio.EvalDist.Monad.UniformTable": None,            # no such module; nothing of it is used
}

# The one change to a definition: `SampleableType.subtype` is not in the VCVio revision for Lean 4.29.
SUBTYPE = ("      SampleableType.subtype S (· ∉ excludedPoints)\n",
           "      SampleableType.ofFintype {y // y ∉ excludedPoints}\n")


def replace_once(text, old, new, path):
    assert text.count(old) == 1, f"{path}: expected one `{old.strip()}`"
    return text.replace(old, new)


def port(path, text):
    lines = text.split("\n")
    out = []
    module = path.startswith(("Model/", "Scheme/"))
    if module:
        # the module system: VCVio for Lean 4.29 is not a module, and a module imports only modules
        assert lines[:2] == ["module", ""], path
        lines = lines[2:]
    for line in lines:
        if line.startswith("public import "):
            name = line[len("public import "):]
            if name in VCVIO_IMPORTS:
                name = VCVIO_IMPORTS[name]
                if name is None:
                    continue
            line = "import " + name
        elif line == "import Tests.Vectors":
            line = "import ModelTests.Vectors"
        out.append(line)
    text = "\n".join(out)
    if module:
        text = replace_once(text, "@[expose] public section\n\n", "", path)
    if path == "Model/SignatureScheme.lean":
        # the `end` of the `public section`
        assert text.endswith("end leanSphincs.Model\n\nend\n"), path
        text = text[:-len("\nend\n")]
    if path == "Model/RandomPermutationModel.lean":
        text = replace_once(text, SUBTYPE[0], SUBTYPE[1], path)
    return text


def main():
    check = "--check" in sys.argv[1:]
    bad = 0
    for source, target in FILES.items():
        text = port(source, open(os.path.join(UPSTREAM, source)).read())
        where = os.path.join(HERE, target)
        if check:
            same = os.path.exists(where) and open(where).read() == text
            print(("ok   " if same else "FAIL ") + f"formal/{target} is the port of upstream's formal/{source}")
            bad += not same
        else:
            os.makedirs(os.path.dirname(where), exist_ok=True)
            with open(where, "w") as f:
                f.write(text)
            print(f"wrote formal/{target}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
