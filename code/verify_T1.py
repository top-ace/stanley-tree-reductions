"""T1 independent finite checks. Python 3.12 + NetworkX 3.7. No input files."""
from collections import Counter
from functools import cache
import sys
import networkx as nx


def expand(G, b):
    H = nx.Graph()
    H.add_nodes_from(G)
    for i, (x, y) in enumerate(G.edges()):
        nx.add_path(H, [x, *((i, j) for j in range(1, b)), y])
    assert nx.is_tree(H) and len(H) == b * (len(G) - 1) + 1
    return H


def rooted(G,v):
    order = list(nx.dfs_preorder_nodes(G,v))
    idx = {x:i for i,x in enumerate(order)}
    return [0]+[next(idx[y] for y in G[x] if idx[y]<idx[x]) for x in order[1:]], order


def shape(G):
    def code(x, p):
        return '(' + ''.join(sorted(code(y,x) for y in G[x] if y != p)) + ')'
    return min(code(x,None) for x in nx.center(G))


@cache
def truth(b,m):
    D = {shape(expand(G,b)): shape(G) for G in nx.nonisomorphic_trees(m)}
    assert len(D) == nx.number_of_nonisomorphic_trees(m)
    return D


def direct(G):
    # All 2^(n-1) edge sets. One postorder pass per mask, independent of b.
    pa,order = rooted(G,next(iter(G)))
    n = len(G)
    U,witness = Counter(),Counter()
    for mask in range(1 << (n-1)):
        w = [1]*n
        parts,singles = [],[]
        for i in range(n-1,0,-1):
            if (mask >> (i-1)) & 1:
                parts.append(w[i])
                if w[i] == 1:
                    singles.append(order[i])
            else:
                w[pa[i]] += w[i]
        parts.append(w[0])
        if w[0] == 1:
            singles.append(order[0])
        lam = tuple(sorted(parts))
        U[lam] += 1
        if len(singles) == 1 and len(parts) > 1 and lam[1] == lam[-1]:
            witness[lam[-1],singles[0]] += 1
    assert sum(U.values()) == 1 << (n-1)
    return U,witness


def dynamic(G):
    # Alternative exact calculation for long chains.
    def visit(x,p):
        D = Counter({(1,()):1})
        for y in G[x]:
            if y == p:
                continue
            child = visit(y,x)
            E = Counter()
            for (r,rest),a in D.items():
                for (s,t),c in child.items():
                    E[r+s,tuple(sorted(rest+t))] += a*c
                    E[r,tuple(sorted(rest+t+(s,)))] += a*c
            D = E
        return D
    U = Counter()
    for (r,t),a in visit(next(iter(G)),None).items():
        U[tuple(sorted((r,)+t))] += a
    assert sum(U.values()) == 1 << (len(G)-1)
    return U


def stats(U,b,m):
    return (sum(c for s,c in U.items() if len(s)==2 and any(i%b==0 for i in s)),
            U[(1,)+(b,)*(m-1)])


def audit_roots(G,b,m,C,P,witness):
    roots = []
    for x in G:
        pa,_ = rooted(G,x)
        sizes = [1]*len(G)
        for i in range(len(G)-1,0,-1):
            sizes[pa[i]] += sizes[i]
        a = sum(s % b == 0 for s in sizes[1:])
        assert a <= m-1 and witness[b,x] == int(a == m-1)
        if a == m-1:
            roots.append(x)
        assert C == sum(s % b in (0,1) for s in sizes[1:])
    assert P == len(roots)
    if P:
        assert C >= 2*(m-1)
    if P and C == 2*(m-1):
        assert P <= m


def partitions(n,smallest=1):
    if not n:
        yield ()
    for i in range(smallest,n+1):
        for t in partitions(n-i,i):
            yield (i,)+t


def inverse(U,V,b,m):
    assert U[(1,)*m] == 1
    tests = zeros = repeated = singleton = 0
    for lam in partitions(m):
        for j in set(lam):
            parts = list(lam)
            parts.remove(j)
            mu = tuple(sorted([b*(j-1)+1]+[b*s for s in parts]))
            assert V[mu] == lam.count(j)*U[lam], (m,b,lam,j,mu,V[mu],U[lam])
            if j == 1:
                singleton += 1
                continue
            tests += 1
            zeros += U[lam] == 0
            repeated += lam.count(j) > 1 and U[lam] > 0
    return Counter(inverse=tests,zero=zeros,repeated_positive=repeated,extra_j1=singleton)


def main():
    assert __debug__, 'do not use -O'
    print('T1 | Python',sys.version.split()[0], '| networkx',nx.__version__)
    totals = Counter()
    for n in range(2,14):
        c = Counter()
        for G in nx.nonisomorphic_trees(n):
            code = shape(G)
            U,witness = direct(G)
            assert U == dynamic(G)
            c.update(trees=1,masks=sum(U.values()))
            for b in range(2,n):
                if (n-1)%b:
                    continue
                m = (n-1)//b + 1
                C,P = stats(U,b,m)
                audit_roots(G,b,m,C,P,witness)
                match = code in truth(b,m)
                assert match == (C == 2*(m-1) and P == m), (G.edges,b,m,C,P)
                c.update(pairs=1,roots=n,true=int(match),
                         C_only=int(C==2*(m-1) and not match),
                         P_only=int(P==m and not match))
        print('n =',n,dict(c),flush=True)
        totals.update(c)
    print('total exhaustive',dict(totals),flush=True)
    for b,max_m in [(2,10),(3,8),(4,7),(5,6),(6,5),(7,5),(8,4),(9,4),(10,4)]:
        c = Counter()
        for m in range(2,max_m+1):
            for G in nx.nonisomorphic_trees(m):
                U,_ = direct(G)
                H = expand(G,b)
                V = dynamic(H)
                assert stats(V,b,m) == (2*(m-1),m)
                c.update(expansions=1)
                c.update(inverse(U,V,b,m))
        print('b =',b,'2 <= m <=',max_m,dict(c),flush=True)
        totals.update(c)
    print('PASS',dict(totals))


if __name__ == '__main__':
    main()
