#!/usr/bin/env python3
"""Exact repair radius N_n(G_0) of GK_2n for n = 6, 7, 8, 9.

What it computes.  The repair distance rho(T) of every tail T and the
repair radius N_n(G_0) = max_T rho(T) of Definition def:repair of
paper/main.tex (Definition 1.2 at commit 9e9f998), for the default gadget
G_0 = {1, ..., 6} and n = 6, 7, 8, 9.  At n = 7 the output gives the two
finite values of Remark rem:thirteen, rho(T(13)) = 1 for the factor tail
and 30 of the 105 tails with rho >= 2.  It is also consistent with
Theorem mthm:factor(3), N_n(G_0) >= 2 at the primes q = 11, 13, 17.

Definitions, as in Section subsec:setup and Definitions def:zero and
def:repair of main.tex.  Put q = 2n - 1 and V_n = Z/q together with a point
infinity.  For t in Z/q the factor F_t pairs infinity with t and each
x != t with 2t - x mod q.  A zero state is a perfect matching P of V_n such
that P u F_t has at least two components for every t, a common edge
counting as a cycle of length two.  A tail is a perfect matching T of
V_n minus G_0, with n - 3 edges, and rho(T) is the least |T minus P| over
zero states P.  The factor tail T(q) is F_{s_0} minus its three edges
{1,6}, {2,5}, {3,4} inside G_0, where s_0 = n + 3.  Infinity is stored as
the integer q and printed as "inf".

Method.  For each tail T and r = 0, 1, 2, ... in turn, every set S of r
edges of T is deleted, and the 2r + 6 freed vertices, the ends of S
together with G_0, are rematched in all (2r+5)!! ways R.  Every perfect
matching P with |T minus P| <= r is one of the completions (T minus S) u R,
so rho(T) is the first r at which some completion is a zero state.  The
set of all zero states is never enumerated.

The completions of one S are tested together by contraction, the
contraction theorem of Paper I (Thm. 2.5), which main.tex cites in the
proof of Lemma lem:forcing.  For each factor F_t the kept edges T minus S
and F_t form paths with both ends in the freed set W, and possibly closed
cycles that avoid W.  A closed cycle means that no completion forms a
Hamiltonian cycle with F_t.  Otherwise the paths pair up W into a matching
sigma_t, and (T minus S) u R u F_t is one cycle exactly when R u sigma_t is
one cycle on W.  So a completion is a zero state exactly when R lies in no
set H(sigma_t) = {R : R u sigma_t is one cycle}.  These sets are memoized
as bit masks over a fixed list of the matchings of W, and the factor loop
stops once their union contains every R.

Checks.  The witness P found for each tail is retested directly against
all q factors with no contraction, and |T minus P| = rho(T) is asserted.
For n = 6, 7 and 8 every rho(T) is also recomputed as the minimum of
|T minus P| over the full list of zero states, found by testing all
(2n-1)!! perfect matchings of V_n.  The script exits with status 1 if the
two computations disagree.

Run.  python3 repair_radius_small.py

Expected output, about 7 seconds in total on one core in CPython 3.12,
most of it in the brute-force check at n = 8.  Tails are enumerated in a
fixed order and the first tail attaining the maximum is printed with a
witness zero state P, so the output is deterministic.

    n=6 q=11 tails=15 N_n(G_0)=2
      rho distribution: 0:0 1:7 2:8
      first tail with rho=2: {0,7} {8,10} {9,inf}
      witness zero state:    {0,2} {1,5} {3,6} {4,10} {7,8} {9,inf}
      factor tail T(11): rho=2
      brute force over all 22 zero states: agrees
    n=7 q=13 tails=105 N_n(G_0)=2
      rho distribution: 0:10 1:65 2:30
      first tail with rho=2: {0,7} {8,9} {10,12} {11,inf}
      witness zero state:    {0,2} {1,4} {3,6} {5,8} {7,9} {10,12} {11,inf}
      factor tail T(13): rho=1
      brute force over all 520 zero states: agrees
    n=8 q=15 tails=945 N_n(G_0)=2
      rho distribution: 0:35 1:407 2:503
      first tail with rho=2: {0,7} {8,9} {10,11} {12,14} {13,inf}
      witness zero state:    {0,14} {1,2} {3,4} {5,6} {7,12} {8,9} {10,11} {13,inf}
      factor tail T(15): rho=2
      brute force over all 3120 zero states: agrees
    n=9 q=17 tails=10395 N_n(G_0)=3
      rho distribution: 0:431 1:4318 2:5639 3:7
      first tail with rho=3: {0,7} {8,16} {9,15} {10,14} {11,13} {12,inf}
      witness zero state:    {0,2} {1,15} {3,6} {4,7} {5,8} {9,16} {10,14} {11,13} {12,inf}
      factor tail T(17): rho=3
"""

import itertools
import sys

GADGET = (1, 2, 3, 4, 5, 6)
RANGE = (6, 7, 8, 9)
BRUTE_FORCE_MAX_N = 8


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
    """Partner array of a matching of range(size), -1 at uncovered vertices."""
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


class Completions:
    """Fixed lists of the perfect matchings of range(m) and memoized masks."""

    def __init__(self):
        self.lists = {}
        self.masks = {}

    def matchings(self, m):
        """Partner arrays of all perfect matchings of range(m), in a fixed order."""
        if m not in self.lists:
            self.lists[m] = [partner_array(r, m) for r in perfect_matchings(list(range(m)))]
        return self.lists[m]

    def mask(self, sigma):
        """Bit i set exactly when matching i of range(len(sigma)) u sigma is one cycle."""
        mask = self.masks.get(sigma)
        if mask is None:
            bits = ["1" if is_hamiltonian(r, sigma) else "0" for r in self.matchings(len(sigma))]
            mask = int("".join(reversed(bits)), 2)
            self.masks[sigma] = mask
        return mask


def contract(f, kept, freed, index):
    """Matching that kept u f induces on the freed vertices, or None at a closed cycle."""
    sigma = [-1] * len(freed)
    on_paths = 0
    for i, w in enumerate(freed):
        if sigma[i] >= 0:
            continue
        x = f[w]
        on_paths += 2
        while kept[x] >= 0:
            x = f[kept[x]]
            on_paths += 2
        j = index[x]
        sigma[i] = j
        sigma[j] = i
    if on_paths < len(f):
        return None
    return tuple(sigma)


def repair_at_radius(tail, r, factors, completions):
    """A zero state P with |T minus P| <= r, from deleting r edges of T, or None."""
    size = len(factors[0])
    for deleted in itertools.combinations(range(len(tail)), r):
        kept_edges = [e for i, e in enumerate(tail) if i not in deleted]
        freed = sorted(GADGET + tuple(v for i in deleted for v in tail[i]))
        kept = partner_array(kept_edges, size)
        index = [-1] * size
        for i, w in enumerate(freed):
            index[w] = i
        everything = (1 << len(completions.matchings(len(freed)))) - 1
        hamiltonian = 0
        for f in factors:
            sigma = contract(f, kept, freed, index)
            if sigma is not None:
                hamiltonian |= completions.mask(sigma)
                if hamiltonian == everything:
                    break
        if hamiltonian != everything:
            first = (~hamiltonian & (hamiltonian + 1)).bit_length() - 1
            rematch = completions.matchings(len(freed))[first]
            return kept_edges + [(freed[a], freed[b]) for a, b in enumerate(rematch) if a < b]
    return None


def repair_distance(tail, factors, completions):
    """rho(T) and a witness zero state, by increasing radius."""
    for r in range(len(tail) + 1):
        witness = repair_at_radius(tail, r, factors, completions)
        if witness is not None:
            return r, witness
    raise RuntimeError("no zero state within distance n - 3")


def distance(tail, matching):
    """|T minus P|, the number of edges of T that are not edges of P."""
    edges = {frozenset(e) for e in matching}
    return sum(1 for e in tail if frozenset(e) not in edges)


def label(v, q):
    """Paper label of vertex v of V_n."""
    return "inf" if v == q else str(v)


def show(matching, q):
    """Edges of a matching in the paper's labels, sorted by their smaller end."""
    edges = sorted(tuple(sorted(e)) for e in matching)
    return " ".join("{" + label(a, q) + "," + label(b, q) + "}" for a, b in edges)


def factor_tail(n):
    """T(q) = F_{s_0} minus {1,6}, {2,5}, {3,4}, with s_0 = n + 3."""
    f = factor(n, n + 3)
    return [(x, f[x]) for x in range(len(f)) if x < f[x] and x not in GADGET]


def brute_force_rho(n, factors, tails):
    """rho of every tail as the minimum over the full list of zero states."""
    size = 2 * n
    zeros = [m for m in perfect_matchings(list(range(size)))
             if is_zero_state(partner_array(m, size), factors)]
    return len(zeros), [min(distance(t, z) for z in zeros) for t in tails]


def run(n, completions):
    """Compute and print rho over all tails and N_n(G_0) for one n."""
    q = 2 * n - 1
    factors = [factor(n, t) for t in range(q)]
    tail_set = [v for v in range(q + 1) if v not in GADGET]
    tails = list(perfect_matchings(tail_set))
    rhos = []
    witnesses = []
    for tail in tails:
        rho, witness = repair_distance(tail, factors, completions)
        if not is_zero_state(partner_array(witness, 2 * n), factors):
            raise AssertionError(f"witness is not a zero state at n={n}")
        if distance(tail, witness) != rho:
            raise AssertionError(f"witness distance differs from rho at n={n}")
        rhos.append(rho)
        witnesses.append(witness)
    radius = max(rhos)
    counts = [rhos.count(r) for r in range(radius + 1)]
    worst = rhos.index(radius)
    position = {frozenset(map(frozenset, t)): i for i, t in enumerate(tails)}
    factor_rho = rhos[position[frozenset(map(frozenset, factor_tail(n)))]]
    print(f"n={n} q={q} tails={len(tails)} N_n(G_0)={radius}")
    print("  rho distribution: " + " ".join(f"{r}:{c}" for r, c in enumerate(counts)))
    print(f"  first tail with rho={radius}: {show(tails[worst], q)}")
    print(f"  witness zero state:    {show(witnesses[worst], q)}")
    print(f"  factor tail T({q}): rho={factor_rho}")
    if n <= BRUTE_FORCE_MAX_N:
        count, brute = brute_force_rho(n, factors, tails)
        verdict = "agrees" if brute == rhos else "DISAGREES"
        print(f"  brute force over all {count} zero states: {verdict}")
        if brute != rhos:
            sys.exit(1)


def main():
    """Run n = 6, 7, 8, 9 in turn."""
    completions = Completions()
    for n in RANGE:
        run(n, completions)
        sys.stdout.flush()


if __name__ == "__main__":
    main()
