"""Finite tests using two separate representations. Python 3.10+."""
from collections import Counter


def direct(n):
    steps = 0
    while n != 2:
        t, w = 0, 1
        while n:
            n, d = divmod(n, 4)
            t += d*w
            w *= 2
        n = t
        steps += 1
    return steps


def bits(n):
    # Read alternating bits independently.
    s = bin(n)[2:][::-1]
    return int(s[::2][::-1], 2) + 2*int(s[1::2][::-1] or "0", 2)


def compressed(p, a):
    # A suffix below p^2 contributes X+2Y. Even suffixes have X=2u.
    # Count u+Y=t by intersecting the two allowed intervals.
    hist = Counter()
    for t in range(p + p//2 - 1):
        ways = min(t, p//2-1) - max(0, t-p+1) + 1
        n = p*bits(a) + 2*t
        h = 1
        while n != 2:
            n = bits(n)
            h += 1
        hist[h] += ways
    return hist


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in range(2, 6):
        p = 2**(2**(k-1))
        b = p*p
        for a in range(2, 6):
            hist = compressed(p, a)
            if k <= 4:
                brute = Counter(direct(n) for n in range(a*b, (a+1)*b, 2))
                assert brute == hist
            assert hist == {k+1: b//8, k+2: 3*b//8}
        print(f"k={k}, B={b}, per block {sorted(hist.items())}")
    assert [n for n in range(32,48,2) if direct(n)==3] == [32,46]
    print("Three-step cases in [32,48)", [n for n in range(32,48,2) if direct(n)==3])
    assert Counter(direct(n) for n in range(8,12,2)) == {2:1, 3:1}
    assert Counter(direct(n) for n in range(16,32,2)) != {3:2, 4:6}
