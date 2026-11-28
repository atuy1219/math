"""Independent exhaustive orbit check and moving-frame identity, no Lean required."""
import argparse


def step(s, n):
    mask = (1 << n) - 1
    left = ((s << 1) | (s >> (n-1))) & mask
    right = (s >> 1) | ((s & 1) << (n-1))
    return (~left & ~(s ^ right)) & mask


def cycle(n):
    s, seen = 1, {}
    while s not in seen:
        seen[s] = len(seen)
        s = step(s, n)
    return seen[s], len(seen) - seen[s]


def template(n, t):
    masks = ((0,), (0,1,2), (0,2), (0,1,2,3,4),
             (0,2,3,4), (0,1,2,3,4,6))
    k = t if t < 4 else 4 + t % 2
    s = sum(1 << ((t-j) % n) for j in masks[k])
    return s ^ ((1 << n)-1) if k % 2 else s


def check(limit):
    states = 0
    for n in range(11, limit+1):
        expected = n if n % 2 == 0 else 2*n
        assert cycle(n) == (4, expected), (n, cycle(n))
        s = 1
        for t in range(4+expected+1):
            assert s == template(n,t), (n,t,s,template(n,t))
            s = step(s,n)
            states += 1
    print(f'Widths 11..{limit}: all {limit-10} pass; {states} template comparisons.')
    print('Small widths (width, transient, period):')
    print([(n,*cycle(n)) for n in range(1,11)])

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--limit', type=int, default=1000)
    check(p.parse_args().limit)
