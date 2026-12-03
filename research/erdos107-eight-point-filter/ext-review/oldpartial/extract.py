"""Reproduce templates.txt from the immutable previous archive: extract.py certificates.zip > templates.txt"""
import hashlib,json,sys,zipfile
from pathlib import Path
p=Path(sys.argv[1])
assert hashlib.sha256(p.read_bytes()).hexdigest()=='fdeaeefa8e98f226d69eb215a8aeb959526effb3d1e0daf5a58c85eb191012fc'
with zipfile.ZipFile(p) as z:
    for stem in [f'{kind}-{i}' for kind in ('tree','walk') for i in range(1,9)]:
        rows=json.loads(z.read(f'compact/{stem}.json'))['required_triples']
        print(stem,len(rows))
        for row in rows:print(*row)
