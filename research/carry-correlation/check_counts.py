"""Compare balanced-digit products with exhaustive counts of residues."""
from collections import Counter
from itertools import product
from math import comb


def admissible_residues(base, depth):
    half = base // 2
    return {
        sum(digit * base**position for position, digit in enumerate(digits))
        for digits in product(range(half + 1), repeat=depth)
    }


def joint_product(base, depth, shifts):
    half = base // 2
    weight = 1
    for _ in range(depth):
        lower, upper = 0, half
        upper_shifts = []
        for shift in shifts:
            quotient, digit = divmod(shift, base)
            if digit <= half:
                upper = min(upper, half - digit)
                upper_shifts.append(quotient)
            else:
                lower = max(lower, base - digit)
                upper_shifts.append(quotient + 1)
        weight *= max(0, upper - lower + 1)
        shifts = upper_shifts
    return weight


def main():
    periods = pair_offsets = ordered_pairs = joint_tests = 0
    for base in (3, 5, 7, 9, 11):
        half = base // 2
        for depth in range(11):
            period = base**depth
            if period > 20_000 or (half + 1)**depth > 2_200:
                break
            allowed = admissible_residues(base, depth)
            overlaps = Counter((y - x) % period for x in allowed for y in allowed)
            periods += 1
            ordered_pairs += len(allowed)**2
            for shift in range(period):
                for offset in (shift, shift + 3 * period):
                    assert overlaps[shift] == joint_product(base, depth, [offset])
                pair_offsets += 1
            single_digit_energy = (half + 1)**2 + 2 * sum(i*i for i in range(1, half+1))
            assert sum(count**2 for count in overlaps.values()) == single_digit_energy**depth
            if period <= 125:
                # Exhaust all ordered pairs of offsets, including coincidences and zero.
                for shifts in product(range(period), repeat=2):
                    observed = sum(all((x+t) % period in allowed for t in shifts) for x in allowed)
                    assert joint_product(base, depth, shifts) == observed
                    joint_tests += 1
    binomial_tests = 0
    for prime in (3, 5, 7, 11):
        half = prime // 2
        for depth in (1, 2, 3):
            period = prime**depth
            max_offset = 2*half + 3
            passes = [comb(2*n, n) % prime != 0 for n in range(period + max_offset)]
            for last in range(max_offset + 1):
                count = sum(all(passes[x:x+last+1]) for x in range(period))
                expected = max(0, half+1-last)*(half+1)**(depth-1)
                assert count == expected
                binomial_tests += 1
    print(f"{binomial_tests} direct central-binomial window checks.")
    print(f"{periods} periods, {ordered_pairs:,} ordered residue pairs, "
          f"{pair_offsets:,} offsets checked twice; {joint_tests:,} two-offset tests.")


if __name__ == "__main__":
    main()
