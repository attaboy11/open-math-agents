"""Validate and count the globally valid clauses derived from PanPapag's suffix colorings."""
from itertools import combinations
from pathlib import Path
import re

WITNESSES = {
    120: 26945389779863470526902518284906533185539590687946884887638704128,
    121: 25912170586154463699641568074869039146540536000887425121386496,
    122: 3496722439854303494945725189285851062075591683054962045158948864,
}


def validated_templates():
    text = Path(__file__).with_name("PrefixTemplates.lean").read_text()
    specs = re.findall(r"⟨(\d+), (\d+), (\d+), \[([\d, ]+)\]⟩", text)
    assert len(specs) == 24
    for bound, start, step, points in specs:
        span, first, difference = map(int, (bound, start, step))
        red = {int(value) for value in points.split(", ")}
        forced_blue = set()
        for a in range(span + 1):
            for d in range(1, (span - a) // 2 + 1):
                triple = {a, a + d, a + 2 * d}
                assert not triple <= red
                if len(triple & red) == 2:
                    forced_blue.update(triple - red)
        blue_row = {first + i * difference for i in range(15)}
        assert len(blue_row) == 15 and blue_row <= forced_blue
        yield span, red


def main():
    clauses = {
        frozenset(offset + scale * p for p in red)
        for span, red in validated_templates()
        for scale in range(1, 217 // span + 1)
        for offset in range(218 - span * scale)
    }
    assert len(clauses) == 1262
    for p, mask in WITNESSES.items():
        violated = sum(all((mask >> k) & 1 for k in clause) for clause in clauses)
        assert violated == 4
        print(f"p={p}: {violated} clauses exclude the published red suffix.")
    print(f"{len(clauses):,} distinct affine clauses on the 218-position board.")


if __name__ == "__main__":
    main()
