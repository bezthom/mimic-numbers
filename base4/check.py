"""Finite checks for base 4, divisor 2. Run with Python 3.9+ and assertions on."""
from functools import lru_cache


def step(n):
    total = 0
    weight = 1
    while n:
        n, r = divmod(n, 4)
        total += weight * r
        weight *= 2
    return total


def height(n):
    assert n > 0 and n % 2 == 0
    h = 0
    while n != 2:
        t = step(n)
        assert 0 < t < n and t % 2 == 0
        n = t
        h += 1
    return h


def peak(h):
    return 1 << (1 << h)


# D(x) reads the binary digits of x in base 4.
def spread(x):
    return int(format(x, 'b'), 4)


def children(t):
    m = t // 2
    for y in range(m + 1):
        yield spread(t - 2*y) + 2*spread(y)


# Another way to count and sum preimages, splitting at the units digit.
@lru_cache(None)
def moments(t):
    if t < 2:
        return 1, t
    count = total = 0
    for d in range(t % 2, 4, 2):
        c, s = moments((t-d)//2)
        count += c
        total += 4*s + d*c
    return count, total


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    forward = [[] for _ in range(5)]
    for n in range(2, peak(4)+1, 2):
        h = height(n)
        if h < 5:
            forward[h].append(n)
    assert forward[2] == [6, 8, 16]
    assert list(children(2)) == [4, 2]  # 2 is already at the target
    assert forward[0] == [2]
    print('height,count,maximum')
    print('0,1,2')
    current = [4]
    for h in range(1, 5):
        assert sorted(current) == forward[h]
        assert max(current) == peak(h)
        print(h, len(current), peak(h), sep=',')
        if h < 4:
            current = [q for t in current for q in children(t)]

    count5 = count6 = 0
    for t in current:
        c = s = 0
        for n in children(t):
            assert step(n) == t
            c += 1
            s += n
            count6 += n//2 + 1
        assert (c, s) == moments(t)
        count5 += c
    assert count5 == sum(t//2 + 1 for t in forward[4])
    assert count6 == sum(c + s//2 for c, s in map(moments, forward[4]))
    print(5, count5, peak(5), sep=',')
    print(6, count6, peak(6), sep=',')


if __name__ == '__main__':
    main()
