"""Generate and check a rational trial potential for the (21, 15) incidence graph."""

import argparse
import hashlib
import json
from fractions import Fraction

from verify21 import subsets, validate, weight


VOLTAGE_DENOMINATOR = 2**28
CONDUCTANCE_SCALE = 2**30
CAP = Fraction(260328214468, 258301092943)
SHORT_COEFFICIENTS = ((530, 0), (523, 28), (595, 43), (471, 42))


def round_ratio(numerator, denominator):
    """Round to nearest, choosing the larger integer in a tie."""
    return (2 * numerator + denominator) // (2 * denominator)


def trial(short):
    fine = subsets(21, 16)
    coarse = subsets(21, 15)
    coarse_weights = [weight(21, mask) for mask in coarse]
    coarse_indices = {mask: j for j, mask in enumerate(coarse)}

    rows = []
    col_weights = [0] * len(coarse)
    for mask in fine:
        neighbors = [coarse_indices[mask ^ (1 << bit)] for bit in range(20)
                     if mask & (1 << bit)]
        row_weight = weight(21, mask)
        total = sum(coarse_weights[j] for j in neighbors)
        entries = [(j, row_weight * coarse_weights[j] // (total * CONDUCTANCE_SCALE))
                   for j in neighbors]
        assert all(conductance > 0 for _, conductance in entries)
        rows.append((entries, sum(conductance for _, conductance in entries)))
        for j, conductance in entries:
            col_weights[j] += conductance

    d = VOLTAGE_DENOMINATOR
    floor_delta = round_ratio(d * (CAP.denominator - CAP.numerator), CAP.denominator)
    delta = [max(floor_delta, d - round_ratio(d * weight_j, CONDUCTANCE_SCALE * total))
             for weight_j, total in zip(coarse_weights, col_weights)]
    potential = [0] * len(coarse)
    previous_step = [0] * len(coarse)
    rounds = 12 if short else 14
    for index in range(rounds):
        alpha, beta = SHORT_COEFFICIENTS[min(index, 3)] if short else (512, 48)
        col_totals = [0] * len(coarse)
        for entries, total in rows:
            mean = round_ratio(sum(c * potential[j] for j, c in entries), total)
            for j, conductance in entries:
                col_totals[j] += conductance * mean
        for j, total in enumerate(col_totals):
            residual = delta[j] + round_ratio(total, col_weights[j]) - potential[j]
            step = round_ratio(alpha * residual + beta * previous_step[j], 256)
            previous_step[j] = step
            potential[j] += step

    return {"n": 21, "k": 15, "cap": str(CAP), "denominator": d,
            "numerators": potential}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--short", action="store_true", help="Use the 12-pass schedule.")
    args = parser.parse_args()
    candidate = trial(args.short)
    result = validate(candidate)
    packed = json.dumps(candidate["numerators"], separators=(",", ":")).encode("ascii")
    result["rounds"] = 12 if args.short else 14
    result["trial_numerators_sha256"] = hashlib.sha256(packed).hexdigest()
    margin = (Fraction(result["approximate_factor_lower_bound"])
              - Fraction(result["edge_error_upper_bound"]))
    assert margin > (Fraction(3, 100) if args.short else Fraction(3, 5))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
