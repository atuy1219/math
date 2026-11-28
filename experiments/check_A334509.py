#!/usr/bin/env python3
"""Independent finite-ring verification using Wolfram's rule-number truth table."""
import argparse
from math import lcm


def step(x, n):
    mask = (1 << n) - 1
    left = ((x << 1) | (x >> (n - 1))) & mask
    right = (x >> 1) | ((x & 1) << (n - 1))
    y = 0
    for neighborhood in range(8):
        if (41 >> neighborhood) & 1:
            term = mask
            for j, state in enumerate((right, x, left)):
                term &= state if (neighborhood >> j) & 1 else ~state
            y |= term
    return y


def orbit_formula(n, t):
    phase = t % 4
    exceptions = ((0,), (0, 1, 2), (0, 2), (0, 1, 3, 4))[phase]
    x = sum(1 << ((t - a) % n) for a in exceptions)
    return x ^ ((1 << n) - 1) if phase % 2 else x


def exact_cycle(n):
    seen = {}
    x = 1
    t = 0
    while x not in seen:
        seen[x] = t
        x = step(x, n)
        t += 1
    return seen[x], t - seen[x]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-width', type=int, default=1000)
    args = parser.parse_args()
    if args.max_width < 7:
        parser.error('max-width must be >= 7')
    total = 0
    for n in range(7, args.max_width + 1):
        p = lcm(4, n)
        x = 1
        seen = set()
        for t in range(p):
            assert x not in seen, ('premature repeat', n, t)
            assert x == orbit_formula(n, t), ('orbit mismatch', n, t)
            seen.add(x)
            x = step(x, n)
            total += 1
        assert x == 1, ('not periodic', n, p)
    print(f'PASS: widths 7..{args.max_width}; {total:,} distinct orbit states checked')
    print('Small widths (width, transient, exact period):')
    for n in range(1, 7):
        print(n, *exact_cycle(n))


if __name__ == '__main__':
    main()
