"""Independently reproduce the finite A225538 classification and first-hit times."""

from collections import Counter


def reverse(n):
    digits = 0
    while n:
        n, last = divmod(n, 10)
        digits = 10 * digits + last
    return digits


def step(n):
    incremented = n + 1
    return incremented + reverse(incremented)


def first_palindrome(n, limit):
    for index in range(1, limit + 1):
        n = step(n)
        if reverse(n) == n:
            return index, n
    return None, None


def main():
    results = {n: first_palindrome(n, 23) for n in range(3984)}
    exceptions = [n for n, (index, _) in results.items() if index is None]
    assert exceptions == [1895, 1985, 2894, 2984, 3893, 3983]
    assert all(step(n) == 8877 for n in exceptions)

    histogram = Counter(index for index, _ in results.values() if index is not None)
    last_hits = [(n, value) for n, (index, value) in results.items() if index == 23]
    assert sum(histogram.values()) == 3978
    assert last_hits == [(1996, 34754666645743), (2995, 34754666645743)]
    print("First-hit counts by step", sorted(histogram.items()))
    print("Seeds first hitting at step 23 and their palindrome", last_hits)
    print("Seeds with no hit through step 23", exceptions)


if __name__ == "__main__":
    main()
