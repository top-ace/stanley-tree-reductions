"""Finite checks for the two-tail theorem. Run with Python 3 and NetworkX.

Direct checks enumerate all edge subsets of actual simple trees using only
their edge lists. A separate path expansion enumerates cuts on the spine.
The larger search uses rooted expansions, never tree-isomorphism guesses.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import networkx as nx


def sizes(G, a, d, mask):
    # The low bits of mask keep the corresponding edges, including both bridges.
    vertices, edges = G
    parent = list(range(vertices))
    size = [1] * vertices

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v

    while mask:
        k = mask & -mask
        x, y = edges[k.bit_length() - 1]
        x, y = find(x), find(y)
        assert x != y
        parent[x] = y
        size[y] += size[x]
        size[x] = 0
        mask ^= k
    u, v = find(a), find(d)
    rem = tuple(sorted(s for i, s in enumerate(size) if s and i != u and i != v))
    return size[u], 0 if u == v else size[v], rem


def raw(G, a, d):
    """Coefficients in ordered rooted slots x,y. y=0 means they coalesced."""
    assert nx.is_tree(G) and set(G) == set(range(len(G)))
    t = len(G), list(G.edges)
    return Counter(sizes(t, a, d, mask) for mask in range(1 << len(t[1])))


def ordinary(T):
    ans = Counter()
    for (x, y, rest), m in T.items():
        ans[tuple(sorted((x,) + ((y,) if y else ()) + rest))] += m
    return ans


def canon(G, a, par=None, mark=None):
    return (a == mark, tuple(sorted(canon(G, b, a, mark) for b in G[a] if b != par)))


def graphs(n):
    if n == 1:
        yield nx.empty_graph(1)
    else:
        yield from nx.nonisomorphic_trees(n)


def rootings(n):
    seen = set()
    for G in graphs(n):
        for a in G:
            key = canon(G, a)
            if key not in seen:
                seen.add(key)
                yield G, a


def cores(n):
    if n == 0:
        yield nx.Graph(), None, None, True
    seen = set()
    for G in graphs(n) if n else ():
        for a, d in product(G, repeat=2):
            key = canon(G, a, mark=d)
            if key not in seen:
                seen.add(key)
                yield G, a, d, key == canon(G, d, mark=a)


def unite(K, A, D):
    G, a, d, _ = K
    F, u = A
    H, v = D
    vertices = [list(g) for g in (G, F, H)]
    T = nx.disjoint_union_all((G, F, H))
    x = len(G) + vertices[1].index(u)
    y = len(G) + len(F) + vertices[2].index(v)
    if G:
        T.add_edge(vertices[0].index(a), x)
        T.add_edge(vertices[0].index(d), y)
    else:
        T.add_edge(x, y)
    return T, x, y


def axis(K):
    G, a, d, _ = K
    if not G:
        return []
    path = nx.shortest_path(G, a, d)
    H = G.copy()
    H.remove_edges_from(zip(path, path[1:]))
    return [canon(H, v) for v in path]


def prod(F, H):
    out = Counter()
    for (i, p), u in F.items():
        for (j, q), v in H.items():
            out[i+j, tuple(sorted(p + q))] += u * v
    return out


def diff(F, H):
    ans = F.copy()
    ans.subtract(H)
    return {x: n for x, n in ans.items() if n}


def shut(F):
    out = Counter()
    for (i, p), u in F.items():
        out[0, tuple(sorted(p + (i,)))] += u
    return out


def deg(F):
    return max((i for (i, _), v in F.items() if v), default=-1)


def top(F):
    return {p: v for (i, p), v in F.items() if i == deg(F) and v}


@cache
def L(t):
    out = Counter({(1, ()): 1})
    for z in t[1]:
        out = prod(out, L(z) + shut(L(z)))
    return out


def axis_slots(spine):
    # The two extra vertices stand for tail roots and have zero mass.
    one = Counter({(0, ()): 1})
    ans = Counter()
    for mask in range(1 << (len(spine) + 1)):
        blocks = [one]
        for j, factor in enumerate([L(t) for t in spine] + [one]):
            if mask >> j & 1:
                blocks.append(one)
            blocks[-1] = prod(blocks[-1], factor)
        if len(blocks) == 1:
            for (i, p), m in blocks[0].items():
                ans[True, i, 0, p] += m
        else:
            middle = one
            for b in blocks[1:-1]:
                middle = prod(middle, shut(b))
            for (i, p), l in prod(blocks[0], middle).items():
                for (j, q), r in blocks[-1].items():
                    ans[False, i, j, tuple(sorted(p + q))] += l*r
    return ans


def assemble(K, A, D):
    ans = Counter()
    for (together, k, h, p), z in K.items():
        for (i, q), u in A.items():
            for (j, r), v in D.items():
                x, y = (i+k+j, 0) if together else (i+k, j+h)
                ans[x, y, tuple(sorted(p+q+r))] += z*u*v
    return ans


def direct(max_c=5):
    ncores = Counter()
    checks = Counter()
    for c in range(max_c+1):
        for K in cores(c):
            sym = K[-1]
            kind = ("edge" if not c else "same" if K[1] == K[2]
                    else "mirror" if sym else "asymmetric")
            ncores[kind] += 1
            s = axis(K)
            assert (s[::-1] == s) == sym
            slots = axis_slots(s)
            prefix = [0]
            for t in s:
                prefix.append(prefix[-1] + deg(L(t)))
            assert prefix[-1] == c and len(set(prefix)) == len(prefix)
            assert slots[True, c, 0, ()] == 1
            assert Counter({i: m for (joint, i, j, p), m in slots.items()
                            if not joint and i+j == c}) == Counter(prefix)
            if sym:
                assert all(slots[False, j, i, p] == m
                           for (joint, i, j, p), m in slots.items() if not joint)
            for g in range(1, 5 if c <= 3 else 4):
                roots = list(rootings(g))
                data = {}
                for i, A in enumerate(roots):
                    for j, D in enumerate(roots):
                        T, a, d = unite(K, A, D)
                        value = raw(T, a, d)
                        assert assemble(slots, L(canon(*A)), L(canon(*D))) == value
                        rawU = ordinary(value)
                        assert sum(rawU.values()) == 2**(2*g+c-1)
                        data[i, j] = rawU
                        checks[kind, "graphs"] += 1
                for (i, j), value in data.items():
                    back = data[j, i]
                    if sym:
                        assert value == back
                    for k in range(len(roots)):
                        uu = data[k, k]
                        assert (value == uu) == (i == k == j)
                        assert (value + back == uu + uu) == (i == k == j)
                        checks[kind, "triples"] += 1
    for k in sorted(ncores):
        print(f"{k:11} kernels={ncores[k]:3} raw_graphs={checks[k,'graphs']:5} "
              f"ordered_triples={checks[k,'triples']:5}")


def parity(F):
    return frozenset((k, p) for (k, p), m in F.items() if m % 2)


def truncate(F, g):
    return tuple(sorted((k, p, m) for (k, p), m in F.items() if k > g and m))


def derivative(F, i):
    ans = Counter()
    for (k, p), m in F.items():
        if i in p:
            z = p.index(i)
            ans[k, p[:z] + p[z+1:]] += m * p.count(i)
    return ans


def child_data(t):
    return [(deg(L(a)), a) for a in t[1]]


def coeff_check(A, D, B, u, a2):
    """Both orders contribute, including for i=j (a second derivative)."""
    k = deg(B)-u
    num = 0
    for c in range(5):
        for K in cores(c):
            spine = axis(K)
            prefix = [0]
            for t in spine:
                prefix.append(prefix[-1] + deg(L(t)))
            slots = axis_slots(spine)
            s = ordinary(assemble(slots, A, D)) + ordinary(assemble(slots, D, A))
            v = ordinary(assemble(slots, B, B))
            dx = diff(s, v + v)
            dx = {(0, p): n for p, n in dx.items()}
            dd = derivative(derivative(dx, u), u+c)
            fac = (k in prefix) + (c-k in prefix) - 4
            assert fac < 0 and dd == {(0, p): fac*z for p, z in a2.items()}
            num += 1
    return num


def roots_check(max_g=8):
    for g in range(1, max_g+1):
        rr = [canon(G, a) for G, a in rootings(g)]
        vals = [L(t) for t in rr]
        assert len(set(map(parity, vals))) == len(rr)
        for G, a in rootings(g):
            assert {(i, p): n for (i, _, p), n in raw(G, a, a).items()} == L(canon(G, a))
        keys = {truncate(prod(f, f), g): i for i, f in enumerate(vals)}
        assert len(keys) == len(rr)
        pairs = survives = cap_checks = markers = descent = 0
        for i, j in combinations_with_replacement(range(len(rr)), 2):
            pairs += 1
            a, d = vals[i], vals[j]
            ad = prod(a, d)
            k = keys.get(truncate(ad, g))
            if k is None or i == j == k:
                continue
            survives += 1
            b = vals[k]
            da, dd = diff(a, b), diff(d, b)
            chi = diff(ad, prod(b, b))
            assert deg(chi) <= g
            u = max(deg(da), deg(dd))
            assert 2*u > g and u < g
            v = 2*u-g
            sig = diff(a+d, b+b)
            assert deg(da) == deg(dd) == u and deg(sig) == v
            assert top(da) == {p: -z for p, z in top(dd).items()}
            assert top(prod(da, da)) == top(sig)
            r = max(s for t in (rr[i], rr[j], rr[k]) for s, _ in child_data(t))
            if r < u:
                assert all(not derivative(f, u) for f in (a, d, b))
                markers += coeff_check(a, d, b, u, top(sig))
            else:
                assert all(sum(s == r for s, _ in child_data(t)) == 1
                           for t in (rr[i], rr[j], rr[k]))
                assert derivative(a, r) == derivative(d, r) == derivative(b, r)
                descent += 1
        # Check cap derivatives on all true roots, including cases where no
        # nontrivial triple survives truncation.
        for t in rr:
            for r, z in child_data(t):
                if 2*r > g:
                    rest = list(t[1])
                    rest.remove(z)
                    assert derivative(L(t), r) == L((False, tuple(rest)))
                    cap_checks += 1
        print(f"g={g} roots={len(rr):4} candidate_pairs={pairs:6} "
              f"nontrivial_high_matches={survives:3} large_caps={cap_checks:3} "
              f"descents={descent:2} double_marks={markers:4}")


if __name__ == "__main__":
    print("Direct edge-subset enumeration: c=0..3, g=1..4; c=4..5, g=1..3")
    direct()
    print("Tail checks by rooted expansion, cross-checked against direct edge subsets")
    roots_check()
    print("All finite checks passed.")
