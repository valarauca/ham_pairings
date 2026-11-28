#!/usr/bin/env python3
"""Exact census of the zero states of GK_2n for 1 <= n <= 6.

What it verifies.  Proposition prop:small of paper/main.tex (Proposition 2.1
at commit 9e9f998), Z_n = {} for 1 <= n <= 5.  As a control it also verifies
|Z_6| = 22, the count of Proposition prop:census and Theorem
mthm:threshold(3).

Definitions, as in Section subsec:setup and Definition def:zero of
main.tex.  Put q = 2n - 1 and V_n = Z/q together with a point infinity, so
|V_n| = 2n.  For t in Z/q the factor F_t pairs infinity with t and each
x != t with 2t - x mod q.  A perfect matching P of V_n is a zero state when
P u F_t has at least two components for every t, a common edge counting as
a cycle of length two.  Here infinity is stored as the integer q and printed
as "inf".

Method.  Every perfect matching of V_n is generated, (2n-1)!! of them, with
no symmetry reduction.  Each is tested against all q factors.  P u F_t is
one cycle exactly when the walk from vertex 0 that alternates an edge of P
and an edge of F_t returns to 0 after visiting all 2n vertices.

Run.  python3 zero_states_small.py

Expected output, in well under a second.  The exit status is 0 when every
count matches the expected value and 1 otherwise.

    n=1  q=1   matchings=1      zero_states=0   expected=0   ok
    n=2  q=3   matchings=3      zero_states=0   expected=0   ok
    n=3  q=5   matchings=15     zero_states=0   expected=0   ok
    n=4  q=7   matchings=105    zero_states=0   expected=0   ok
    n=5  q=9   matchings=945    zero_states=0   expected=0   ok
    n=6  q=11  matchings=10395  zero_states=22  expected=22  ok
"""

import sys

EXPECTED = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 22}


def factor(n, t):
    """Partner array of F_t on V_n, with infinity at index q = 2n - 1."""
    q = 2 * n - 1
    f = [0] * (q + 1)
    f[q] = t
    f[t] = q
    for x in range(q):
        if x != t:
            f[x] = (2 * t - x) % q
    return f


def perfect_matchings(vertices):
    """Yield each perfect matching of the list `vertices` as a list of pairs."""
    if not vertices:
        yield []
        return
    a = vertices[0]
    for i in range(1, len(vertices)):
        rest = vertices[1:i] + vertices[i + 1:]
        for m in perfect_matchings(rest):
            yield [(a, vertices[i])] + m


def partner_array(pairs, size):
    """Partner array of a perfect matching of range(size) given as pairs."""
    p = [-1] * size
    for a, b in pairs:
        p[a] = b
        p[b] = a
    return p


def is_hamiltonian(p, f):
    """True when the union of the perfect matchings p and f is one cycle."""
    v = 0
    length = 0
    while True:
        v = f[p[v]]
        length += 2
        if v == 0:
            return length == len(p)


def is_zero_state(p, factors):
    """True when p forms a Hamiltonian cycle with none of the factors."""
    return not any(is_hamiltonian(p, f) for f in factors)


def double_factorial(k):
    """k!! for odd k >= -1."""
    out = 1
    while k > 1:
        out *= k
        k -= 2
    return out


def main():
    """Count zero states for n = 1..6 and compare with the expected values."""
    all_ok = True
    for n in range(1, 7):
        q = 2 * n - 1
        factors = [factor(n, t) for t in range(q)]
        total = 0
        zeros = 0
        for m in perfect_matchings(list(range(q + 1))):
            total += 1
            if is_zero_state(partner_array(m, q + 1), factors):
                zeros += 1
        ok = zeros == EXPECTED[n] and total == double_factorial(q)
        all_ok = all_ok and ok
        print(f"n={n:<2} q={q:<3} matchings={total:<6} zero_states={zeros:<3} "
              f"expected={EXPECTED[n]:<3} {'ok' if ok else 'MISMATCH'}")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
