"""Build the single integrated Lean source from the signed archive and this directory."""
from pathlib import Path
import hashlib, re
D=Path(__file__).resolve().parent
source=(D.parent/'erdos1052-divisor-cost'/'DivisorCost.lean').read_text()
assert hashlib.sha256(source.encode()).hexdigest()=='6a3688f10532a64f83bc168d772c23c5a9054cd91294607d8a2d98865619d232'
for name in ['half/Affine','half/Half','branch/Antichain','branch/Precision','roots/WagstaffDescent','chains/Variation']:
    part=(D/(name+'.lean')).read_text()
    source+='\n'+re.sub(r'^import [^\n]+\n','',part,flags=re.M).strip()+'\n'
assert not re.search(r'\b(sorry|sorryAx|unsafe|native_decide|admit|axiom|implemented_by)\b',source)
print(len(source.splitlines()),'lines,',source.count('#print axioms'),'axiom queries')
print('SHA-256',hashlib.sha256(source.encode()).hexdigest())
Path('Combined.lean').write_text(source)
