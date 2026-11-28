"""Exact GF(2) polynomial checks, independent of the Lean proof."""

def divmod_gf2(p, d):
    q = 0
    while p and p.bit_length() >= d.bit_length():
        j = p.bit_length() - d.bit_length()
        q ^= 1 << j
        p ^= d << j
    return q, p

for n in range(3, 13):
    L = 2 ** (n - 2)
    bits = [(pow(3, k, 2 ** (n + 1)) >> n) & 1 for k in range(2 ** n)]
    assert bits[L:2*L] == [1 - x for x in bits[:L]]
    assert bits[:2*L] == bits[2*L:]
    p = sum(x << k for k, x in enumerate(bits))
    v = 0
    q = p
    for i in range(n, -1, -1):
        d = 1 << i
        quotient, remainder = divmod_gf2(q, (1 << d) | 1)
        if not remainder:
            v += d
            q = quotient
    assert v == 3 * L - 1
    assert q.bit_count() % 2 == 1
    print(f'n={n:2}, exact multiplicity={v:4}, predicted={3*L-1:4}')
