#!/usr/bin/env python3
"""Reconstruct the compact Green 14 certificate from the signed Lean source.

Run with the proof file as the sole argument, alongside the four archived
H*.min3.d6.tree files. Use --trees to specify a different archive directory.
The program writes the topology receipt to stdout. Semantic leaf replay is
provided separately by replay.cpp, and Lean verifies the mathematical proof.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


SOURCE_HASH = '81c74658c9431d8d6faae7a370c7461c20fdec63205bde2eebd46060cd07867e'
TREE_HASHES = (
    'eea4e7d8f067b8964a3935cebbcf0c63572a8555d47d1d832fcdc7fe029d2ee5',
    '6a63d071a95f54953648830c0681218e62625c60f1367371d3bcdc22570713a6',
    '4aa07105ddc1c0a9bd2e467e8fb90519f55e68e82757d3a7809857d86b03adcd',
    'b5b1917cf06a5a155672c1f68fbde1b1457037ab5bb94f6073b4e01fdad2e5ff',
)
FULL_TREE_HASH = 'b4421ebf87b6e1cb740c88408f8339f48f34aeb94d51026a74a776adc0cd2be5'
RED = 1 << 121
BLUE = (1 << 217) | (((1 << 13) - 1) << 108)
TARGET = 'OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H2'
BATCH = re.compile(
    r'private theorem (b\d+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\n'
    r'(.*?)(?=\n\n)', re.DOTALL)
TOKEN = re.compile(r'0x[0-9a-f]+|b\d+|br|u|[0-9]+|[()]')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_pinned(path, digest):
    contents = path.read_bytes()
    require(sha256(contents).hexdigest() == digest, f'SHA-256 mismatch for {path.name}')
    return contents


def unpack(height, code, lanes):
    """Consume the low-bit-first preorder encoding of one packed batch."""
    decisions = bytearray()
    leaves = 0

    def visit(depth):
        nonlocal code, leaves
        if depth == 0 or code & 1 == 0:
            if depth > 0:
                code >>= 1
            decisions.append(255)
            leaves += 1
            return
        pivot = (code >> 1) & 255
        require(pivot < 218, 'packed pivot outside the board')
        decisions.append(pivot)
        code >>= 9
        visit(depth - 1)
        visit(depth - 1)

    visit(height + 1)
    require(code == 0, 'unused packed bits')
    require(0 < leaves <= 2**lanes, 'batch does not fit its lane allocation')
    return decisions, leaves


def reconstruct(proof):
    require('def rootR121 : Nat := 1 <<< 121\n' in proof, 'unexpected red root')
    require('def rootB121 : Nat := (1 <<< 217) ||| (((1 <<< 13) - 1) <<< 108)\n' in proof,
            'unexpected blue root')
    prefix, marker, body = proof.partition('private theorem u ')
    require(marker and 'theorem target121_of_closed ' in prefix, 'missing endpoint bridge')
    wrapper = body.partition('set_option')[0]
    require('rejectCompact 218 g 3 [2,2,2,2,2,5] h c s = true' in wrapper,
            'unexpected packed checker or round schedule')
    require(proof.endswith(f'theorem OMA.solution : {TARGET} :=\n'
                           '  OMA.W315FirstRed.target121_of_closed OMA.W315FirstRed.complete121\n'),
            'unexpected registered theorem')
    sections = {}
    for name, red, blue, expression in BATCH.findall(body):
        require(name not in sections, f'duplicate section {name}')
        sections[name] = int(red, 16), int(blue, 16), expression
    root_decl = 'private theorem complete121 : ClosedState 218 (rootR121, rootB121) :=\n'
    require(body.count(root_decl) == 1, 'expected one root theorem')
    root = body.split(root_decl)[1].split('\n\n')[0]
    seen = set()
    counts = {'packed_batches': 0, 'terminal_leaves': 0, 'explicit_splits': 0}
    tree = bytearray()

    def expand(expression, red, blue):
        tokens = TOKEN.findall(expression)
        require(''.join(tokens) == ''.join(expression.split()), 'unknown Lean expression token')
        cursor = iter(tokens)

        def read(current_red, current_blue):
            token = next(cursor)
            if token != '(':
                require(token in sections and token not in seen, f'invalid section reference {token}')
                seen.add(token)
                rr, bb, subexpression = sections[token]
                require((rr, bb) == (current_red, current_blue), f'wrong initial masks in {token}')
                expand(subexpression, rr, bb)
                return
            operator = next(cursor)
            if operator == 'br':
                pivot = int(next(cursor))
                require(0 <= pivot < 218, 'explicit pivot outside the board')
                tree.append(pivot)
                counts['explicit_splits'] += 1
                read(current_red | (1 << pivot), current_blue)
                read(current_red, current_blue | (1 << pivot))
            elif operator == 'u':
                lanes = int(next(cursor))
                height = int(next(cursor))
                code = int(next(cursor), 16)
                batch, leaves = unpack(height, code, lanes)
                tree.extend(batch)
                counts['packed_batches'] += 1
                counts['terminal_leaves'] += leaves
            else:
                raise ValueError(f'unknown operator {operator}')
            require(next(cursor) == ')', 'missing closing parenthesis')

        read(red, blue)
        require(next(cursor, None) is None, 'unexpected expression suffix')

    expand(root, RED, BLUE)
    require(seen == sections.keys(), 'unused section theorem')
    return tree, len(seen), counts


def audit(source, directory):
    content = read_pinned(source, SOURCE_HASH)
    branches = [read_pinned(directory / f'H{i}.min3.d6.tree', digest)
                for i, digest in enumerate(TREE_HASHES, 1)]
    # Red and blue children are serialized in that order.
    expected = (bytes([106, 132]) + branches[0] + branches[1] +
                bytes([102]) + branches[2] + branches[3])
    actual, sections, counts = reconstruct(content.decode('utf-8'))
    require(actual == expected, 'source tree differs from the four archived branches')
    digest = sha256(actual).hexdigest()
    require(digest == FULL_TREE_HASH, 'unexpected complete tree hash')
    return {'source_sha256': SOURCE_HASH, 'bytes': len(content), 'exact_tree_sha256': digest,
            'section_theorems': sections, **counts}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proof', type=Path, help='compact signed Lean source')
    parser.add_argument('--trees', type=Path, default=Path(__file__).resolve().parent,
                        help='directory containing H1 through H4 .min3.d6.tree files')
    args = parser.parse_args()
    try:
        result = audit(args.proof, args.trees)
    except (ValueError, OSError, StopIteration) as error:
        parser.exit(1, f'audit failed: {error}\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
