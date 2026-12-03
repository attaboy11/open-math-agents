"""Regenerate the original walk, independently certifying every positive/negative tangent-sector pair."""
from pathlib import Path
import subprocess,tempfile,sys,json
root=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    s=(root.parent/'backgrounds.cpp').read_text()
    s=s.replace('int main(int argc,char**argv)', '#include "independent.inc"\nint main(int argc,char**argv)')
    s=s.replace('heptfree++;proposal.hex=', 'check_state(proposal.p,t,proposal.base,heptfree);heptfree++;proposal.hex=')
    s=s.replace('std::ofstream table("selection.tsv");','finish_scan();\n    std::ofstream table("selection.tsv");')
    (w/'audit.cpp').write_text(s);(w/'witnesses.txt').write_bytes((root/'witnesses.txt').read_bytes())
    subprocess.run(['c++','-std=c++17','-O3','-I',str(root),str(w/'audit.cpp'),'-o',str(w/'audit')],check=True)
    r=subprocess.run([w/'audit',root.parent/'assemblies.txt','3891447','26000'],capture_output=True,text=True,cwd=w,check=True)
    assert json.loads(r.stdout)==json.loads((root.parent/'walk.json').read_text())
    result=json.loads((w/'independent.json').read_text());original=json.loads((root/'result.json').read_text())
    assert result['regenerated_distinct_backgrounds']==original['distinct_new_backgrounds']
    assert result['covered_directed_sectors']==original['sectors_checked']
    print(json.dumps(result,indent=2))
