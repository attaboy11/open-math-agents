"""Verify the 33 rational points in a JSON file against every seven-subset."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('input', type=Path)
    parser.add_argument('--binary', type=Path, default=Path(__file__).with_name('direct'))
    args = parser.parse_args()
    raw = args.input.read_bytes()
    spec = json.loads(raw)
    heights, point = spec['heights'], spec['point']
    if len(heights) != 32 or len(point) != 3 or any(type(v) is not int for v in heights + point) or point[2] == 0:
        raise ValueError('Expected 32 integer heights and three homogeneous integers with nonzero Z')
    output = subprocess.run([str(args.binary.resolve())], input=' '.join(map(str, heights + point))+'\n',
                            text=True, capture_output=True)
    if output.returncode:
        raise SystemExit(output.stderr or f'Verifier exited with status {output.returncode}')
    receipt = json.loads(output.stdout)
    receipt['input_sha256'] = hashlib.sha256(raw).hexdigest()
    receipt['cpp_sha256'] = hashlib.sha256(Path(__file__).with_name('direct.cpp').read_bytes()).hexdigest()
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    main()
