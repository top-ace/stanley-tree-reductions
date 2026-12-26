"""Direct edge-subset verification of the numerical controls in the paper."""
from collections import Counter
import itertools
import networkx as nx

from verify_T1 import expand, stats, shape, truth
from verify_T2 import cuts, root_series, mul, project
from verify_T34 import mark, add, scale, mass, direct as connected
from verify_threshold import graph, body, shifted


def two(a, b):
    left, right = graph(a), graph(b)
    t = nx.disjoint_union(left, right)
    t.add_edge(0, len(left))
    assert nx.is_tree(t)
    return t


def test_product():
    o = ()
    a, d, b = (o,)*4, ((o,),)*2, (o,o,(o,))
    ea, ed, eb = [cuts(graph(s),0) for s in (a,d,b)]
    assert mul(ea,ed)==mul(eb,eb)
    u, v = [cuts(two(*p)) for p in ((a,d),(b,b))]
    assert len(graph(a))==len(graph(d))==len(graph(b))==5
    assert project(u,5)==project(v,5)==Counter({(2,):1,(1,1):1})
    assert root_series(u,5,2)==root_series(v,5,2)==eb
    assert u[1,1,3,5]==9 and v[1,1,3,5]==8
    assert [cuts(graph(s))[1,1,3] for s in (a,d,b)]==[6,3,4]
    print("Product: shared quotient and truncated root, [p5 p3 p1^2] = 9 and 8.")


def test_singleton():
    for b in range(2,21):
        t=expand(nx.empty_graph(1), b)
        u=cuts(t)
        assert u==Counter({(1,): 1}) and stats(u,b,1)==(0,1)
    print("One-vertex subdivision: (C,P) = (0,1) for b = 2,...,20.")


def test_missing_conditions():
    for b,edges,expected in (
        (2,[(0,1),(1,2),(0,3),(0,4)],(4,2)),
        (3,[(0,1),(1,2),(1,3),(1,4),(0,5),(5,6)],(5,3)),
    ):
        t=nx.Graph(edges)
        assert len(t)==2*b+1 and stats(cuts(t),b,3)==expected
        assert shape(t) not in truth(b,3)
        print("One test alone: b =",b,"m = 3, (C,P) =",expected)
    a,b=nx.path_graph(4),nx.star_graph(3)
    p,q=[t.subgraph([0,1,2]).copy() for t in (a,b)]
    assert nx.is_isomorphic(p,q) and connected(p)[0][0]==connected(q)[0][0]
    assert not nx.is_isomorphic(a,b) and (cuts(a)[2,2],cuts(b)[2,2])==(1,0)
    assert connected(a)[0][0]!=connected(b)[0][0]
    print("Without equal original U: P4 and K1,3 both have deletion P3.")
    o=()
    a,b=graph(((o,),(),o)),graph(((),(o,o)))
    assert nx.is_isomorphic(a,b) and cuts(a)==cuts(b)
    assert (a.degree[0],b.degree[0])==(3,2)
    assert connected(a)[0][1]==connected(b)[0][1]
    assert body((o,o),3)==(9,6,1)
    print("Unequal ends: the same five-vertex tree and pool admit different central bags.")


def test_path():
    u=cuts(nx.path_graph(6))
    half=sorted(itertools.chain.from_iterable([p[0]]*c for p,c in u.items() if len(p)==2))
    assert half==[1,1,2,2,3]
    print("Six-vertex path: smaller sides",half)


def direct_pairs(a, gamma, arms):
    n=2*a+1
    p,q=[tuple(sorted(l+r)) for l,r in arms]
    assert mass(tuple((Counter(p)&Counter(q)).elements()))==gamma
    assert all(mass(side)==a-1 for pair in arms for side in pair)
    t,r=[graph(pair) for pair in arms]
    assert len(t)==len(r)==n
    u,v=cuts(t),cuts(r)
    assert u!=v
    assert mark(u,n,3,1,wipe=a)[a+1:]==mark(v,n,3,1,wipe=a)[a+1:]
    x,y=shifted(u,a,3),shifted(v,a,3)
    for pool, z in ((p,x),(q,y)):
        assert z==12-3*((0,0,0)+body(pool,3))[a]
    return x,y,u,v


def test_endpoint():
    o=()
    d,s=(o,),(o,o)
    arms=(((o,o,d),( (s,), )), ((o,s),((o,d),)))
    x,y,_,_=direct_pairs(5,1,arms)
    p,q=[tuple(sorted(l+r)) for l,r in arms]
    diff=add(body(p,3),scale(-1,body(q,3)))
    assert diff[:3]==(54,45,9) and not any(diff[3:])
    assert (x,y)==(-1392,-1365)
    print("Eleven vertices: G-G' = 9(X+2)(X+3), endpoint evaluations",x,y)


def test_sharpness():
    o=()
    d,e=(o,o),(o,o,o)
    for h in range(3):
        r,s=(e,)+(o,)*h, (d,)+(o,)*(h+1)
        arms=(((d,)+(o,)*(h+2),(r,)), ((e,)+(o,)*(h+1),(s,)))
        x,y,u,v=direct_pairs(h+6,h+1,arms)
        assert x==y
        n=13+2*h
        gap=mark(u,n,3,1)[1]-mark(v,n,3,1)[1]
        assert gap==4*3**(h+2)
        print("Sharpness: n =",n,"equal shifted values =",x,"singleton gap =",gap)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    test_singleton()
    test_missing_conditions()
    test_product()
    test_path()
    test_endpoint()
    test_sharpness()
    print("PASS: all examples by independent edge subsets.")
