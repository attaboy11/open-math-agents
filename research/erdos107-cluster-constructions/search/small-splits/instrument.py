"""Insert streaming calls into the exact earlier walk without touching its PRNG."""
from pathlib import Path
root=Path(__file__).resolve().parent
s=(root.parent/'backgrounds.cpp').read_text()
assert s.count('int main(int argc,char**argv)')==1 and s.count('heptfree++;proposal.hex=')==1
s=s.replace('int main(int argc,char**argv)', '#include "scan.inc"\nint main(int argc,char**argv)')
s=s.replace('heptfree++;proposal.hex=', 'check_state(proposal.p,t,proposal.base,heptfree);heptfree++;proposal.hex=')
s=s.replace('std::ofstream table("selection.tsv");','finish_scan();\n    std::ofstream table("selection.tsv");')
(root/'walk-and-check.cpp').write_text(s)
