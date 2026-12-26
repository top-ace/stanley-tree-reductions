"""Stress the endpoint row and its evaluation root on actual three-host trees.

Exact recursive enumeration of trees, exact integer component partitions.
Below the small cutoff, compare with independent edge-subset enumeration.
"""
import itertools
import sys
from collections import Counter, defaultdict
from functools import cache
from math import prod

import networkx as nx

from verify_T2 import cuts
from verify_T34 import add, mark, mass, mul

@cache
def rooted(n):
    return tuple(forests(n - 1, n - 1))

def forests(n, limit):
    if n == 0:
        yield ()
        return
    for size in range(1, min(limit, n) + 1):
        for x in rooted(size):
            for rest in forests(n-size, size):
                if rest and mass(rest[0])+1 == size and rest[0] > x:
                    continue
                yield (x,)+rest

def graph(s):
    g = nx.Graph()
    def walk(bag):
        i = len(g)
        g.add_node(i)
        for d in bag:
            j = walk(d)
            g.add_edge(i, j)
        return i
    walk(s)
    assert nx.is_tree(g)
    return g

@cache
def factor(s, y):
    """Normalized q+F at boundary y; no use of a cut polynomial."""
    return (y,) + body(s, y)

@cache
def body(s, y):
    return mul(*(factor(t, y) for t in s))

def at(f, x):
    a = 0
    for c in reversed(f):
        a = a*x + c
    return a

@cache
def attached(t):
    a = Counter({(): 1})
    for u in t:
        c = Counter()
        for i, x in a.items():
            for j, z in attached(u).items():
                c[tuple(sorted(i+j))] += x*z
        a = c
    c = Counter(a)
    for i, x in a.items():
        c[tuple(sorted(i + (mass(t)+1-sum(i),)))] += x
    return c

def ordinary(s):
    a = Counter({(): 1})
    for t in s:
        b = Counter()
        for j, x in attached(t).items():
            for i, z in a.items():
                b[tuple(sorted(i+j))] += x*z
        a = b
    c = Counter()
    for i, x in a.items():
        c[tuple(sorted(i + (mass(s)+1-sum(i),)))] += x
    assert sum(c.values()) == 1 << mass(s)
    return c

def shifted(u, m, y):
    return sum(v * prod(y * (1-y)**(i-1) - (y if i == m else 0)
                        for i in part) for part,v in u.items())

def frames(n):
    for a in range(1,(n-1)//2 + 1):
        for c in forests(n-1-2*a,a-1):
            for left, right in itertools.combinations_with_replacement(rooted(a),2):
                yield a,c,left,right

def run(limit, small):
    print(sys.version.split()[0], "NetworkX", nx.__version__)
    print("n  frames  distinct_pools_by_arm_size  collisions_before  after")
    total = Counter()
    witness = None
    for n in range(3,limit+1):
        old = defaultdict(dict)
        new = defaultdict(dict)
        all_pools = set()
        count = 0
        for a,c,l,r in frames(n):
            count += 1
            s = (l,r) + c
            pool = tuple(sorted(c+l+r))
            all_pools.add((a,pool))
            u = ordinary(s)
            if n <= small:
                assert u == cuts(graph(s))
                total["independent_edge_enumerations"] += 1
            for y in (3,-2,5):
                f = body(pool,y)
                assert at(f,1-y) == 1
                f = (0,0,0)+f
                z = shifted(u,a,y)
                assert z == y*(1-y)**2 - y*f[a]
                if y != 3:
                    continue
                row = mark(u,n,3,1,wipe=a)
                assert row[a+1:] == f[a+1:]
                before = row[a+1:]
                after = ((12-z)//3,) + before
                assert after == f[a:]
                old[a,before][pool] = z
                new[a,after][pool] = z
        counts = []
        for i, d in enumerate((old,new)):
            k = 0
            for (a,_),row in d.items():
                for x,z in itertools.combinations(row,2):
                    k += 1
                    h = mass(tuple((Counter(x)&Counter(z)).elements()))
                    assert h+(4 if i else 3) < a
                    if not i and h+4 == a:
                        assert row[x] != row[z]
                        total["resolved_at_a_minus_four"] += 1
                        if witness is None:
                            witness = n,a,h,x,z,row[x],row[z]
            counts.append(k)
        print(n,count,len(all_pools),*counts,flush=True)
        total.update(frames=count, pools=len(all_pools), old_collisions=counts[0],
                     new_collisions=counts[1])
    print("witness n,a,g,pools,shifted values", witness)
    print("totals",dict(total))
    print("PASS: endpoint from the full shifted polynomial, normalization, common-mass implication")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    run(int(sys.argv[1]) if len(sys.argv)>1 else 16,
        int(sys.argv[2]) if len(sys.argv)>2 else 12)
