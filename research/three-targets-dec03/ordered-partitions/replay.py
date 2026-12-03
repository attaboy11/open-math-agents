"""Replay the two rational network certificates; all generated files stay in a temporary directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, hashlib, json, os, resource, subprocess, sys, time

HERE=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--threads',type=int,default=2)
p.add_argument('--out',type=Path,default=Path('replay-report.json'))
args=p.parse_args()
if args.threads<1: p.error('threads must be positive')
def run(argv,work):
    t=time.monotonic()
    cmd=[str(arg) for arg in argv]
    with open(work/'commands.log','a') as f:
        subprocess.run(cmd,cwd=work,stdout=f,stderr=subprocess.STDOUT,check=True)
    return round(time.monotonic()-t,3)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

with TemporaryDirectory() as td:
    w=Path(td)
    cxx=os.environ.get('CXX','c++')
    opts=['-O3','-std=c++20','-fopenmp','-fsanitize=signed-integer-overflow',
          '-fno-sanitize-recover=all']
    report={'smaller_seconds':run([sys.executable,HERE/'verify21.py',HERE/'voltage21.json.gz',
                                   '--out','rank21.json'],w)}
    small=json.loads((w/'rank21.json').read_text())
    assert small==json.loads((HERE/'verified21.json').read_text())
    report['compile_seconds']=run([cxx,*opts,HERE/'rank32.cpp','-o',w/'network'],w)
    report['network_seconds']=run([w/'network',args.threads],w)
    report['mass_seconds']=run([sys.executable,HERE/'mass32.py'],w)
    report.update(threads=args.threads,compiler=subprocess.check_output([cxx,'--version'],text=True).splitlines()[0],
                  compiler_flags=opts,peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    report['large_certificate']=json.loads((w/'rank32.verified.json').read_text())
    report['output_sha256']={n:sha(w/n) for n in ['rank32.ratios.tsv','rank32.groups.tsv',
                               'rank32.residual.json','rank32.verified.json']}
    report['source_sha256']={n:sha(HERE/n) for n in ['rank32.cpp','verify21.py','mass32.py','voltage21.json.gz']}
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
