"""Reproduce the single-file linter input. Write only within this archive."""
from pathlib import Path
root = Path(__file__).resolve().parent
s = (root / "Range.lean").read_text().replace(
    "import OMAStatements.S_oeis_a239963", "import OMAReductions.R_oeis_a239963_R1")
out = root / "proofs" / "oeis-a239963.R1.H1.lean"
out.parent.mkdir(exist_ok=True)
out.write_text(s + """
theorem OMA.solution : OMA.R_oeis_a239963_R1.H1 := by
  exact TriangularBound.registered
""")
