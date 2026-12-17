"""Endpoint recurrences and independent finite checks for OPG-36961.

Run with Python 3.9+ using python3 mimic.py (assertions must be enabled).
The proofs are in the accompanying note. All arithmetic here is exact.
"""
from collections import Counter


def step(n, M=10, b=3):
    """Read the base-M digits at b, e.g. step(77) = 7*3 + 7."""
    assert n >= 0 and 2 <= b < M
    value, weight = 0, 1
    while n:
        n, digit = divmod(n, M)
        value += digit * weight
        weight *= b
    return value


def inverse(t, largest, M=10, b=3):
    """Return the least or greatest n with step(n, M, b) == t."""
    assert t >= 0 and 2 <= b < M
    value, place = 0, 1
    while t:
        tail = t // b if largest else max(0, (t - M + b) // b)
        digit = t - b * tail
        assert 0 <= digit < M
        value += digit * place
        t, place = tail, place * M
    return value


def endpoints(last, M=10, b=3):
    """Yield the two extrema at each height from 0 through last."""
    assert last >= 0 and 2 <= b <= M - b
    D = M - b
    yield D, D
    a, c = 2 * D, inverse(D, True, M, b)
    for h in range(1, last + 1):
        yield a, c
        if h < last:
            a = inverse(a, False, M, b)
            c = inverse(c, True, M, b)


def height(n, M=10, b=3):
    D = M - b
    assert 2 <= b <= D and n > 0 and n % D == 0
    count = 0
    while n != D:
        m = step(n, M, b)
        assert 0 < m < n and m % D == 0
        n, count = m, count + 1
    return count


def check_inverses():
    # For t < b^4 every preimage has at most four base-M digits.
    pairs = total = 0
    for M in range(3, 17):
        for b in range(2, M):
            lo, hi = {}, {}
            for n in range(M**4):
                t = step(n, M, b)
                lo.setdefault(t, n)
                hi[t] = n
            for t in range(b**4):
                assert inverse(t, False, M, b) == lo[t]
                assert inverse(t, True, M, b) == hi[t]
            pairs += 1
            total += b**4
    print('Base pairs checked:', pairs, 'Complete inverse sets checked:', total)


def check_decimal():
    table = list(endpoints(10))
    for h, (a, c) in enumerate(table):
        assert height(a) == height(c) == h
        assert a <= c
        if h <= 6:
            print(h, a, c)
    assert table[0][0] == 7 and table[3][0] == 77
    assert table[4][0] == 28 * table[1][1]
    assert table[5][0] > 28 * table[2][1]
    assert table[6][0] > 1000 * table[3][1]
    assert table[6][1] > 1000 * table[8][0]
    assert [height(i) for i in (21, 28, 77)] == [1, 2, 3]
    assert height(289789899) - height(1002002120) == 2

    limit = 1_000_000
    hist, first, last = Counter(), {}, {}
    for n in range(7, limit + 1, 7):
        h = height(n)
        assert table[h][0] <= n <= table[h][1]
        first.setdefault(h, n)
        last[h] = n
        hist[h] += 1
        if n == 9996:
            print('Through 10000:', dict(sorted(hist.items())))
    for h, (a, c) in enumerate(table):
        if a <= limit:
            assert first[h] == a
        if c <= limit:
            assert last[h] == c
    assert sum(hist.values()) == limit // 7
    print('Through 1000000:', dict(sorted(hist.items())))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are active.')
    check_decimal()
    check_inverses()
