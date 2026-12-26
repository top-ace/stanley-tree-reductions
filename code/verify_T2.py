"""Exhaustive tests on unlabelled finite trees. All arithmetic is exact.

Run with Python 3.12+ and NetworkX. No symbolic algebra library, tables,
randomness, or connectivity oracle is used in the polynomial computation.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
import sys

import networkx as nx


def cuts(tree, root=None):
    """Independent subset enumeration by union/find. Keys are sorted tuples."""
    nodes = list(tree)
    index = {v: i for i, v in enumerate(nodes)}
    e = [(index[u], index[v]) for u, v in tree.edges()]
    assert len(e) + 1 == len(nodes) and nx.is_tree(tree)
    c = Counter()
    for bits in range(1 << len(e)):
        state = [-1] * len(nodes)
        for i, (u, v) in enumerate(e):
            if bits >> i & 1:
                continue
            while state[u] >= 0:
                u = state[u]
            while state[v] >= 0:
                v = state[v]
            assert u != v
            state[u] += state[v]
            state[v] = u
        if root is not None:
            u = index[root]
            while state[u] >= 0:
                u = state[u]
            state[u] = 0
        c[tuple(sorted(-d for d in state if d < 0))] += 1
    assert sum(c.values()) == 2 ** (len(nodes) - 1)
    return c


def treecode(t, u, parent=None):
    return tuple(sorted(treecode(t, v, u) for v in t[u] if v != parent))


def mul(p, q, limit=None):
    c = Counter()
    for a, x in p.items():
        for b, y in q.items():
            if limit is None or sum(a) + sum(b) < limit:
                c[tuple(sorted(a + b))] += x * y
    return Counter({a: v for a, v in c.items() if v})


def power(p, k, limit=None):
    c = Counter({(): 1})
    for _ in range(k):
        c = mul(c, p, limit)
    return c


def root_series(u, b, N):
    """Suppress t: the weight of a low monomial is its t-exponent."""
    f = Counter()
    for parts, v in u.items():
        if parts[-1] > (N - 1) * b:
            f[parts[:-1]] += v
    assert f[()] == 1
    g = Counter({(): 1})
    for i in range(1, b):
        r = power(g, N, i + 1)
        for m in set(f) | set(r):
            if sum(m) == i and f[m] != r[m]:
                g[m] = Fraction(f[m] - r[m], N)
    assert power(g, N, b) == f
    return g


def project(u, b):
    return Counter({tuple(i // b for i in m): v for m, v in u.items()
                    if all(i % b == 0 for i in m)})


def signature(p):
    return tuple(sorted(p.items()))


@lru_cache(None)
def q_factor(b, j, p):
    q = Counter()
    for lows, v in power(dict(p), j).items():
        q[tuple(sorted(lows + (b * j - sum(lows),)))] += v
    return q


@lru_cache(None)
def subst(b, p, H):
    acc = Counter()
    for m, x in H:
        v = Counter({(): x})
        for j in m:
            v = mul(v, q_factor(b, j, p))
        acc.update(v)
    return acc


def geometry(t, b):
    """Detect the actual connected tiling and its ports directly in the graph."""
    n = len(t)
    l = list(nx.dfs_preorder_nodes(t))
    parent = dict(nx.dfs_predecessors(t, l[0]))
    mass = dict.fromkeys(t, 1)
    boundary = []
    forbidden = False
    for v in l[:0:-1]:
        m = mass[v]
        if m % b == 0:
            boundary.append((parent[v], v))
        elif min(m, n - m) > b:
            forbidden = True
        mass[parent[v]] += m
    f = t.copy()
    f.remove_edges_from(boundary)
    blocks = list(nx.connected_components(f))
    assert all(len(s) % b == 0 for s in blocks)
    tile = len(blocks) == n // b
    if not tile:
        return False, forbidden, None, None
    li = {v: i for i, s in enumerate(blocks) for v in s}
    ports = [set() for _ in blocks]
    h = nx.Graph()
    for u, v in boundary:
        h.add_edge(li[u], li[v])
        ports[li[u]].add(u)
        ports[li[v]].add(v)
    assert nx.is_tree(h)
    assert forbidden == any(len(z) > 1 for z in ports)
    if forbidden:
        return True, True, h, None
    codes = [treecode(f, next(iter(z))) for z in ports]
    return True, False, h, codes


def family(n):
    return nx.nonisomorphic_trees(n) if n > 1 else [nx.empty_graph(1)]


def verify(limit):
    bases = {}
    for b in range(2, limit // 2 + 1):
        roots = {}
        for t in family(b):
            for v in t:
                code = treecode(t, v)
                s = signature(cuts(t, v))
                assert roots.setdefault(s, code) == code
        bases[b] = roots
        print(f"rooted b={b} types={len(roots)}")
    totals = Counter()
    first = {}
    for n in range(4, limit + 1):
        div = [b for b in bases if n % b == 0 and n // b >= 2]
        if not div:
            continue
        part = Counter()
        for t in family(n):
            u = cuts(t)
            part["unlabelled"] += 1
            for b in div:
                N = n // b
                part["sizes"] += 1
                tile, forbidden, h, codes = geometry(t, b)
                assert u[(b,) * N] == int(tile)
                assert forbidden == any(len(m) == 2 and m[0] > b and m[0] % b
                                        for m in u)
                v = project(u, b)
                if tile:
                    part["tiled"] += 1
                    assert v == cuts(h)
                if codes:
                    part["one_port"] += 1
                uniform = codes is not None and len(set(codes)) == 1
                cand = signature(root_series(u, b, N))
                if cand in bases[b]:
                    part["true_root"] += 1
                    if not uniform:
                        part["root_alone_false_positive"] += 1
                        first.setdefault("root alone", (n, b, sorted(t.edges), cand))
                hits = []
                # The projection is a left inverse, so this tests every fixed B.
                for p, code in bases[b].items():
                    part["fixed_B"] += 1
                    if u == subst(b, p, signature(v)):
                        hits.append(code)
                        assert cand == p
                assert hits == ([codes[0]] if uniform else [])
                if uniform:
                    part["uniform"] += 1
                    part["N=2" if N == 2 else "N=3" if N == 3 else "N>=4"] += 1
                elif codes and cand in bases[b]:
                    first.setdefault("one-port and root", (n, b, sorted(t.edges), cand))
        print("n", n, dict(sorted(part.items())), flush=True)
        totals.update(part)
    print("totals", dict(sorted(totals.items())))
    for key, val in first.items():
        print("negative control", key, val)
    print("PASS: tiling, forbidden two-parts, projection, truncated roots, full membership")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertion checks enabled")
    print(sys.version.split()[0], "NetworkX", nx.__version__)
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
