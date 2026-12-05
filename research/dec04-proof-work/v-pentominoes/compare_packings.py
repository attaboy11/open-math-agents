"""Compare attaboy11's coordinate packings with wzwzwz9394's Dec 2 note #974154.

Run python3 compare_packings.py from any directory. Python's standard library
suffices. The source of the compressed earlier coordinates is recorded in the
adjacent JSON file. Square symmetries act on the complete five-cell tiles.
"""
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def rotate(point, side):
    row, col = point
    return col, side - 1 - row


def transform(tiles, side, turns, transpose=False):
    def apply(point):
        if transpose:
            point = point[::-1]
        for _ in range(turns):
            point = rotate(point, side)
        return point

    return frozenset(frozenset(map(apply, tile)) for tile in tiles)


def earlier_tiles(board, side):
    code = int(board['hex'], 16)
    result = []
    for _ in range(board['records']):
        value = code & 4095
        code >>= 12
        center_r = value % 32
        center_c = (value >> 5) % 32
        dr = 2 * ((value >> 10) % 2) - 1
        dc = 2 * ((value >> 11) % 2) - 1
        tile = {(center_r + dr, center_c + delta) for delta in (-1, 0, 1)}
        tile |= {(center_r + delta, center_c + dc) for delta in (-1, 0, 1)}
        for _ in range(4):
            result.append(frozenset(tile))
            tile = {rotate(point, side) for point in tile}
    assert code == 0
    return result


def from_anchors(anchors):
    tiles = []
    for row, col, a, b in anchors:
        assert a in (0, 1) and b in (0, 1)
        tile = {(row + 2 * a, col + k) for k in range(3)}
        tile |= {(row + k, col + 2 * b) for k in range(3)}
        tiles.append(frozenset(tile))
    return tiles


def verify(tiles, side):
    covered = set()
    corners = {(r, c) for r in (0, side - 1) for c in (0, side - 1)}
    for tile in tiles:
        assert len(tile) == 5 and covered.isdisjoint(tile)
        assert all(0 <= r < side and 0 <= c < side for r, c in tile)
        top = min(r for r, _ in tile)
        left = min(c for _, c in tile)
        assert tile in from_anchors([(top, left, a, b) for a in (0, 1) for b in (0, 1)])
        covered.update(tile)
    rotations = [transform(tiles, side, turns) for turns in range(4)]
    assert all(t == frozenset(tiles) for t in rotations)
    orbit = {transform(tiles, side, turns, reflect)
             for turns in range(4) for reflect in (False, True)}
    return orbit, {'tiles': len(tiles), 'holes': side**2 - len(covered),
                   'vacant_board_corners': len(corners - covered), 'orbit_size': len(orbit)}


def compare():
    note = json.loads((HERE / 'wzwzwz9394-note-974154.json').read_text())
    report = {}
    for n in (34, 36):
        earlier = earlier_tiles(note['boards'][str(n)], n)
        ours = from_anchors(json.loads((HERE / f'found-{n}.json').read_text()))
        first_orbit, first = verify(earlier, n)
        second_orbit, second = verify(ours, n)
        assert first['tiles'] == second['tiles'] == (n**2 - 12) // 5
        assert first['holes'] == second['holes'] == 16
        assert first['vacant_board_corners'] != second['vacant_board_corners']
        assert first_orbit.isdisjoint(second_orbit)
        report[n] = {'wzwzwz9394': first, 'attaboy11': second, 'inequivalent': True,
                     'distinct_labelled_arrangements_exhibited': len(first_orbit | second_orbit)}
    return report


if __name__ == '__main__':
    print(json.dumps(compare(), indent=2))
