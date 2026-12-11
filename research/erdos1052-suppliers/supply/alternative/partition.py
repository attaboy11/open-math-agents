"""Run from the alternative directory after generating ../seeds3."""
from pathlib import Path
from hashlib import sha256

s=Path('../seeds3').read_bytes()
assert sha256(s).hexdigest()=='fc8bc472fb819766dc1a978bf12183bf1dfeb04816803f8a61058fade3a93bac'
Path('seeds3').write_bytes(s)
for n,name,digest in [(3,'three','c44c41eacb99a7097c07d32f31a2a9579afe656e3f16dfce96c6e87482f6ec9d'),
                      (4,'four','0e8d591f083eacacc9c0349798df1fb9587f2f5c2dcb885b894fa2ab768a2255')]:
    data=b''.join(r for r in s.splitlines(True) if sum(int(x)%3==2 for x in r.split())==n)
    assert sha256(data).hexdigest()==digest
    Path(name).write_bytes(data)
