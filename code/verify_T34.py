#!/usr/bin/env python3
"""Exact tests for T3 and T4. No symbolic library or graph hash is used."""
import itertools
import sys
from collections import Counter, defaultdict
from functools import cache
from math import prod

import networkx as nx

ONE = (1,)
X = (0, 1)
tests = Counter()


def add(*polys):
    return tuple(map(sum, itertools.zip_longest(*polys, fillvalue=0)))


def scale(k, f):
    return tuple(k * t for t in f)


def mul(*polys):
    a = ONE
    for b in polys:
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        a = tuple(c)
    return a


def nonzeros(n):
    while n:
        bit = n & -n
        yield bit.bit_length() - 1
        n -= bit


def ordinary_u(tree):
    """Enumerate all retained-edge sets, union the components and forget their names."""
    n = len(tree)
    edges = list(tree.edges)
    u = Counter()
    for m in range(1 << len(edges)):
        p = list(range(n))

        def root(v):
            while p[v] != v:
                v = p[v]
            return v

        for b in nonzeros(m):
            i, j = edges[b]
            p[root(i)] = root(j)
        u[tuple(sorted(Counter(root(i) for i in range(n)).values()))] += 1
    assert sum(u.values()) == 1 << (n - 1)
    tests["edge sets"] += 1 << (n - 1)
    return u


def mark(u, n, alpha, beta, wipe=None):
    """Differentiate first. Then specialize p_j = alpha*(beta-alpha)^(j-1)."""
    w = [0] + [alpha * (beta - alpha) ** (j - 1) for j in range(1, n + 1)]
    if wipe is not None:
        w[wipe] -= alpha * beta ** (wipe - 1)
    out = [0] * (n + 1)
    for part, count in u.items():
        for i, j in enumerate(part):
            out[j] += count * prod(w[k] for k in part[:i] + part[i + 1:])
    return tuple(out)


def direct(tree):
    """Connected vertex sets and actual boundary edges, independent of ordinary_u."""
    n = len(tree)
    adj = [sum(1 << j for j in tree[i]) for i in range(n)]
    a = [[0] * (n + 1) for _ in range(2)]
    f = [[[0] * (n + 1) for _ in range(n)] for _ in range(2)]
    for s in range(1, 1 << n):
        size = s.bit_count()
        internal = sum((adj[v] & s).bit_count() for v in nonzeros(s)) // 2
        if internal != size - 1:
            continue
        boundary = sum((adj[v] & ~s).bit_count() for v in nonzeros(s))
        for k, val in enumerate((2 ** boundary * 3 ** (n - size - boundary), 3 ** boundary)):
            a[k][size] += val
            for r in nonzeros(s):
                f[k][r][size] += val
        tests["connected sets"] += 1
    tests["vertex sets"] += (1 << n) - 1
    return [tuple(x) for x in a], [[tuple(x) for x in row] for row in f]


@cache
def mass(bag):
    return sum(1 + mass(s) for s in bag)


def code(tree, r, p=None):
    return tuple(sorted(code(tree, w, r) for w in tree[r] if w != p))


A = [{}, {}]
F = [{}, {}]
forest = [{}, {}]
u_by_root = {}
profiles = {}
leaf_changes = {}
bag_changes = {}
host_marks = {}
leaf_values = defaultdict(set)
replacements = defaultdict(dict)
pools = defaultdict(dict)
broad = defaultdict(dict)
highs = defaultdict(dict)
by_size = defaultdict(dict)


def record(table, key, val):
    assert table.setdefault(key, val) == val


def product(k, s):
    return mul(*(add(((2 * 3 ** mass(d)) if k == 0 else 3,), F[k][d]) for d in s))


def correction(k, s):
    # Avoid the host. All exterior factors have been multiplied by beta^(mass(s)+1).
    beta, y = ((3, 1), (1, -2))[k]
    ans = (0,)
    for d in s:
        tmp = add(scale(beta, A[k][d]), scale(-y, F[k][d]))
        ans = add(ans, scale(beta ** (mass(s) - mass(d) - 1), tmp))
    return ans


def split_bags(s):
    multiplicities = Counter(s)
    for lengths in itertools.product(*(range(v + 1) for v in multiplicities.values())):
        a = Counter(dict(zip(multiplicities, lengths)))
        yield tuple(a.elements()), tuple((multiplicities - a).elements())


def check_cards(tree, n, r, s, ukey, tkey):
    a = A[0][s]
    for w in tree[r]:
        if tree.degree[w] == 1:
            core = code(tree, r, w)
            # R is the actual induced graph after deleting the specified leaf.
            assert a == add(scale(3, A[0][core]), scale(2 * 3 ** (n - 2), X),
                            mul((-1, 1), F[0][core]))
            record(profiles, (ukey, A[0][core]), core)
            # An integral key for the change alone. The full-tree U is absent.
            delta = add(a, scale(-3, A[0][core]))
            assert delta[-1] != 0
            record(leaf_changes, delta, core)
            leaf_values[tkey].add(A[0][core])
            tests["actual leaf cards"] += 1
    for core, bag in split_bags(s):
        m = mass(bag)
        v = add(scale(3 ** m, add(A[0][core], scale(-1, F[0][core]))),
                scale(3 ** mass(core), correction(0, bag)),
                mul(product(0, bag), F[0][core]))
        assert v == a
        if n <= 9:
            replacements[core][bag] = a
        tests["host decompositions"] += 1


def check_hosts(n, s, u):
    seen = set()
    for i, j in itertools.combinations(range(len(s)), 2):
        l, r = s[i], s[j]
        if mass(l) != mass(r) or (l, r) in seen:
            continue
        seen.add((l, r))
        c = tuple(d for k, d in enumerate(s) if k != i and k != j)
        pool = tuple(sorted(c + l + r))
        m = mass(l) + 1
        a, f, g = (product(1, d) for d in (c, l, r))
        G = mul(a, f, g)
        assert G == product(1, pool)
        H = add(scale(9, a), scale(3, add(f, g)), mul(scale(3, X), a, add(f, g)), mul(X, X, G))
        assert A[1][s] == add(correction(1, pool), mul(X, H))
        K = add(scale(3, a), mul(add(ONE, mul(X, a)), add(f, g)))
        assert H == add(scale(3, K), mul(X, X, G))
        assert add(mul(X, K), (3,)) == mul(add(ONE, mul(X, a)), add((3,), mul(X, add(f, g))))
        key = (m, pool)
        record(broad[key], K, (c, l, r))
        record(host_marks, (G, A[1][s]), (c, l, r))
        tests["three-host decompositions"] += 1
        if any(1 + mass(d) >= m for d in c):
            continue
        assert 2 * m < n
        tail = mark(u, n, 3, 1, wipe=m)[m + 1:]
        assert tail == mul(X, X, X, G)[m + 1:]
        record(pools[key], K, (c, l, r))
        record(highs[n, m, tail], pool, G)
        record(by_size[n, m], pool, (tail, G))
        tests["exactly two largest arms"] += 1


def check_replacements():
    for core, row in replacements.items():
        for (b, v), (d, w) in itertools.combinations(row.items(), 2):
            left, right = 3 ** mass(d), 3 ** mass(b)
            den = add(scale(left, product(0, b)), scale(-right, product(0, d)))
            assert any(den)
            c = add(scale(left, correction(0, b)), scale(-right, correction(0, d)))
            lhs = add(scale(left, v), scale(-right, w))
            rhs = add(scale(3 ** mass(core), c), mul(den, F[0][core]))
            assert lhs == rhs
            # Orient both bags consistently before comparing responses.
            # Equality as rationals is decided with a common power of 3.
            row = scale(3 ** (18-mass(b)-mass(d)-1-mass(core)), lhs)
            while row and not row[-1]:
                row = row[:-1]
            key = (b,d,row) if b<d else (d,b,scale(-1,row))
            record(bag_changes, key, core)
            tests["distinct bag pairs, both trees of order <= 9"] += 1


def check_threshold():
    for (n, m, tail), row in highs.items():
        for left, right in itertools.combinations(row, 2):
            h = mass(tuple((Counter(left) & Counter(right)).elements()))
            print("Equal shifted tail, different pools", (n, m, h, tail), left, right)
            print("Products", row[left], row[right])
            assert h + 2 < m
            tests["distinct pools with equal high tail"] += 1
    for (_, m), row in by_size.items():
        for left, right in itertools.combinations(row, 2):
            h = mass(tuple((Counter(left) & Counter(right)).elements()))
            if h + 2 >= m:
                assert row[left][0] != row[right][0]
                tests["distinct pools at or above threshold"] += 1
                if h + 2 == m:
                    tests["distinct pools at threshold exactly"] += 1
    for name, groups in (("exact", pools), ("broad", broad)):
        tests[name + " fixed-pool pairs"] = sum(len(row) * (len(row) - 1) // 2
                                               for row in groups.values())


def centroid_check(n, u, roots):
    """Include ties in the one-edge table before testing the strict bound."""
    one_cut = Counter({part[0]: count for part, count in u.items() if len(part) == 2})
    assert sum(one_cut.values()) == n - 1
    best = max(one_cut, default=0)
    by_row = 2 * best < n and one_cut[best] == 2
    seen = []
    for s in roots:
        sizes = [1 + mass(d) for d in s]
        arm = max(sizes, default=0)
        if 2 * arm < n and sizes.count(arm) == 2:
            seen.append(arm)
    by_specialization = []
    for m in range(1, (n + 1) // 2):
        # cutoff_m(p_i)=2 for i>=m, otherwise zero.
        atom = sum(cnt * 2 ** len(part) for part, cnt in u.items() if min(part) >= m + 1)
        high_mark = sum(cnt * part.count(n - m) * 2 ** (len(part) - 1)
                        for part, cnt in u.items() if min(part) >= m)
        if atom == 2 and high_mark == 4:
            by_specialization.append(m)
        tests["cutoff tests"] += 1
    assert seen == by_specialization == ([best] if by_row else [])
    tests["one-cut classification"] += 1
    if by_row:
        tests["two maxima certified by one-cut row"] += 1
    strict = max((i for i in one_cut if 2 * i < n), default=0)
    if not by_row and one_cut[strict] == 2:
        tests["false positives if balanced cuts ignored"] += 1
    if n == 6 and sorted(one_cut.elements()) == [1, 1, 2, 2, 3]:
        assert not by_row and strict == 2
        tests["six-vertex-path check"] += 1


def run(limit):
    assert limit >= 6 and __debug__
    print("Python", sys.version.split()[0], "NetworkX", nx.__version__)
    print("All unlabelled free trees through", limit, "vertices, inclusive.")
    print("n  free  rooted  two-max")
    for n in range(1, limit + 1):
        before = len(F[0]), tests["exactly two largest arms"]
        trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
        row = 0
        for tree in trees:
            row += 1
            u = ordinary_u(tree)
            a, f = direct(tree)
            assert a[0] == mark(u, n, 2, 3)
            assert a[1] == mark(u, n, 3, 1)
            ukey = tuple(sorted(u.items()))
            roots = [code(tree, r) for r in range(n)]
            centroid_check(n, u, roots)
            tkey = min(roots)
            record(u_by_root, tkey, ukey)
            checked = set()
            for r, s in enumerate(roots):
                for k in (0, 1):
                    record(A[k], s, a[k])
                    record(F[k], s, f[k][r])
                    bag_product = product(k, s)
                    assert mul(X, bag_product) == f[k][r]
                    record(forest[k], bag_product, s)
                if s not in checked:
                    check_hosts(n, s, u)
                    checked.add(s)
                check_cards(tree, n, r, s, ukey, tkey)
            if n >= 2:
                assert leaf_values[tkey]
            tests["free trees"] += 1
        print(n, row, len(F[0]) - before[0], tests["exactly two largest arms"] - before[1], flush=True)
    assert len(set(u_by_root.values())) == len(u_by_root) == tests["free trees"]
    check_replacements()
    check_threshold()
    tests["different leaf responses without U"] = len(leaf_changes)
    tests["different oriented bag responses without U"] = len(bag_changes)
    tests["three-host allocations from two univariate inputs"] = len(host_marks)
    assert len(leaf_values[min(code(nx.path_graph(3), r) for r in range(3))]) == 1
    assert tests["six-vertex-path check"] == 1
    assert tests["two maxima certified by one-cut row"] == tests["exactly two largest arms"]
    tests["free trees with >1 distinct deletion value"] = sum(len(v) > 1 for v in leaf_values.values())
    tests["rooted trees"] = len(F[0])
    tests["distinct pools with equal high tail"] += 0
    for k, v in sorted(tests.items()):
        print(f"{k}: {v}")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this test with assertions enabled.")
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 12)

