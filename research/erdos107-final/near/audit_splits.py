"""Directly count all convex heptagons in one chosen extension of each seed."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    sources = [HERE.parent / "seeds.json", HERE.parent / "mutations.json"]
    seeds = {
        r["name"]: r for path in sources for r in json.loads(path.read_bytes())["seeds"]
    }
    split = json.loads((HERE / "split-receipt.json").read_bytes())
    records = []
    for candidate in split:
        name = candidate["name"]
        data = seeds[name]["heights"] + candidate["point"]
        result = subprocess.check_output(
            [HERE / "direct"], input=" ".join(map(str, data)) + "\n", text=True
        )
        audit = json.loads(result)
        assert (
            audit["general_position"]
            and audit["triples"] == 5456
            and audit["subsets"] == 4272048
        )
        assert audit["heptagons"] == candidate["heptagons"]
        records.append(dict(name=name, point=candidate["point"], **audit))
    simple = json.loads((HERE / "integer.json").read_bytes())
    h = simple["heights"]
    p = simple["pivot"]
    cuts = [
        (Fraction((p - i) * (h[j] - h[i]), j - i) + h[i] - h[p], i, j)
        for i, j in combinations((i for i in range(len(h)) if i != p), 2)
    ]
    delta, i, j = min(cut for cut in cuts if cut[0] > 0)
    assert (delta, i, j) == (Fraction(229, 20), 11, 31)
    print(
        json.dumps(
            {
                "verified_inputs": {
                    f.name: sha256(f.read_bytes()).hexdigest() for f in sources
                },
                "direct_cpp_sha256": sha256(
                    (HERE / "direct.cpp").read_bytes()
                ).hexdigest(),
                "integer_example_first_ray_crossing": {
                    "delta": str(delta),
                    "line": [i, j],
                },
                "records": records,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
