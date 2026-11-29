"""Count exact ordered representations up to an input factorial, without modular collisions."""
import argparse
import heapq
from collections import Counter


def histogram(bound):
    fact = [1]
    for i in range(1, bound + 1):
        fact.append(fact[-1] * i)
    threshold = fact[-1]
    # In each row i, the allowed column indices start at i; 0! and 1! stay separate.
    pending = [(x * x, i, i) for i, x in enumerate(fact) if x * x <= threshold]
    heapq.heapify(pending)
    tally = Counter()
    maximum_inputs = []
    last_value, count, pairs = 0, 0, 0
    while pending:
        x, i, j = heapq.heappop(pending)
        if x != last_value:
            if count:
                tally[count] += 1
                if count >= 6:
                    maximum_inputs.append(last_value)
            last_value, count = x, 0
        count += 1 if i == j else 2
        pairs += 1
        next_product = x * (j + 1)
        if j < bound and next_product <= threshold:
            heapq.heappush(pending, (next_product, i, j + 1))
    tally[count] += 1
    if count >= 6:
        maximum_inputs.append(last_value)
    return fact, tally, maximum_inputs, pairs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("bound", nargs="?", default=1000, type=int)
    b = parser.parse_args().bound
    if b < 2:
        parser.error("use a bound of at least two so that both 0! and 1! occur")
    factorials, counts, examples, pairs = histogram(b)
    print(f"exact products through {b}!, {pairs:,} unordered index pairs")
    print(f"{sum(counts.values()):,} represented integers")
    print("ordered multiplicity histogram", dict(sorted(counts.items())))
    index = {value: n for n, value in enumerate(factorials)}
    print("inputs with multiplicity at least six", [
        f"{index[x]}!" if x in index else str(x) for x in examples
    ])
