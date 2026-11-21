"""Finite examples in Sections 2 and 3. Run with Python 3 from the project root."""

from itertools import combinations, product
from math import prod


def marked(sites, start, r, u):
    for cell in range(1, 6 * r + 2):
        left = start + (cell - 1) * u
        occupied = sites.intersection(range(left, left + u))
        if cell % 2:
            if occupied:
                return False
        elif len(occupied) != 1 or next(iter(occupied)) % 2:
            return False
    return True


def check_tiles():
    r, u = 1, 3
    length = (6 * r + 1) * u
    cycle = 73
    compulsory = {4, 10, 16, 24, 30, 36, 46, 52, 58}
    optional = (63, 64, 66, 69, 71)
    checks = 0
    for size in range(len(optional) + 1):
        for additions in combinations(optional, size):
            sites = compulsory.union(additions)
            assert all(marked(sites, start, r, u) for start in (0, 21, 42))
            for removed in range(cycle):
                after = sites.difference({removed})
                for first in range(3):
                    pair = (first * length, ((first + 1) % 3) * length)
                    assert any(marked(after, start, r, u) for start in pair)
                    checks += 1
    # Moving the first marked pattern by an odd tile length flips its parity.
    assert not marked({25, 31, 37}, 21, r, u)
    # Every cyclic run lies in its physical span, even across the remainder.
    spans = 0
    for order in range(2 * length, 6 * length):
        count, remainder = divmod(order, length)
        for first in range(count):
            for run in range(1, count + 1):
                starts = [((first + j) % count) * length for j in range(run)]
                occupied = {site for start in starts for site in range(start, start + length)}
                span_length = run * length + (remainder if first + run > count else 0)
                span = {(first * length + j) % order for j in range(span_length)}
                assert occupied <= span and span_length < (run + 1) * length
                spans += 1
    return checks, spans


def legendre(t, p):
    residue = pow(t, (p - 1) // 2, p)
    return -1 if residue == p - 1 else residue


def check_moments():
    primes = (3, 5, 7)
    period = prod(primes)
    assert sum(legendre(t, 3) ** 3 * legendre(t, 5) for t in range(15)) == 0
    assert sum(legendre(t, 3) ** 2 * legendre(t, 5) ** 2 for t in range(15)) == 8
    # Real and imaginary parts are integers. No root or floating-point norm is used.
    coefficients = ((1, 2), (-2, 1), (1, -1))
    squared_norm = sum(a * a + b * b for a, b in coefficients)
    symbols = [tuple(legendre(t, p) for p in primes) for t in range(period)]
    mixed = 0
    for k in range(1, 5):
        for powers in product(range(2 * k + 1), repeat=len(primes)):
            if sum(powers) != 2 * k:
                continue
            observed = sum(prod(v ** e for v, e in zip(row, powers)) for row in symbols)
            expected = 0 if any(e % 2 for e in powers) else prod(
                p - 1 if e else p for p, e in zip(primes, powers)
            )
            assert observed == expected
            mixed += 1
        moment = 0
        for row in symbols:
            real = sum(v * a for v, (a, _) in zip(row, coefficients))
            imag = sum(v * b for v, (_, b) in zip(row, coefficients))
            moment += (real * real + imag * imag) ** k
        pairings = prod(range(1, 2 * k, 2))
        assert moment <= period * pairings * squared_norm ** k
    return mixed


if __name__ == "__main__":
    deletions, spans = check_tiles()
    patterns = check_moments()
    print(f"PASS: {deletions} tile completion/deletion tests; {spans} cyclic spans.")
    print(f"PASS: the two modulo-15 examples, {patterns} mixed periods, four complex moments.")
