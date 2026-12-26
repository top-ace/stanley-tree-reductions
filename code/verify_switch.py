"""Sharpness of the common-mass condition at each prescribed branch count gap.

All generated frames are real unlabelled rooted trees. Test both the parameter
kept free by a single integer encoding and direct cuts in the smaller cases.
"""
from collections import Counter
from math import prod

from verify_T2 import cuts
from verify_T34 import mul, add, scale, mass, mark
from verify_threshold import body, graph
from verify_profiles import star, homogeneous


def trim(f):
    while f and f[-1]==0:
        f=f[:-1]
    return f


def diff(f,g):
    return trim(add(f,scale(-1,g)))


def frame(x,y):
    # Central host has no further branches.
    return (((),)+x,(y,))


def generate(h,k):
    o=()
    d=(o,o)
    if h>0:
        a=(d,)+(o,)*h
        b=((o,)*(h+2),)
    else:
        a=((o,),d)
        b=(o,((o,),o))
    assert not (Counter(a)&Counter(b))
    assert mass(a)==mass(b)==(h or 2)+3 and len(a)-len(b)==h
    return a+(o,)*k,b+(o,)*k


def pool(v):
    return tuple(sorted(v[0]+v[1]))


def direct(v,m,u):
    return sum(c*prod(u-u*(1+u)**(m-1) if i==m else u for i in p)
               for p,c in v.items())


def test(h,k):
    x,y=generate(h,k)
    v,t=frame(x,y),frame(y,x)
    p,q=pool(v),pool(t)
    e=h or 2
    m=k+e+5
    n=2*m+1
    assert len(p)-len(q)==h and all(mass(u)==m-1 for u in v+t)
    assert mass(tuple((Counter(p)&Counter(q)).elements()))==k+1==m-e-4
    assert p!=q
    w=1<<n
    delta=diff(star(p,w),star(q,w))
    assert len(delta)-1+3==m-1
    for s in (p,q):
        assert star(s,w)==tuple(homogeneous(c,n-3-i,w) for i,c in enumerate(body(s,w)))
    # For larger examples the comparison here is an exact polynomial
    # identity. For the smaller ones recompute from all edge subsets.
    lx=(w,1)
    core=diff(mul(*([lx]*h)),((1+w)**h,)) if h else (0,-1,1)
    expect=scale(w**2*(1+w)**(m),mul(*([lx]*(k+1)),core))
    assert delta==expect
    bdiff=diff(body(x,3),body(y,3))
    assert bdiff
    gap=mul((0,3),(2,3,3,1),bdiff)
    if n<=17:
        a,b=[cuts(graph(z)) for z in (v,t)]
        assert a!=b
        assert direct(a,m,w)==direct(b,m,w)
        # Each marked univariate has coefficients at most n*2^(n-1)
        # before the distinguished alteration. Compare the folded rows
        # directly as an additional check of the high-order identity.
        assert mark(a,n,w,1+w,wipe=m)[m+1:]==mark(b,n,w,1+w,wipe=m)[m+1:]
        assert diff(mark(a,n,3,1),mark(b,n,3,1))==gap
        return True
    return False


def run():
    if not __debug__:
        raise RuntimeError("run without -O")
    tall=Counter()
    for h in range(13):
        for k in range(13):
            tall["families"]+=1
            tall["direct_pairs"]+=int(test(h,k))
            star.cache_clear()
            body.cache_clear()
    print("Ranges: 0 <= h,k <= 12. Exclusively two arms, no central branches.")
    print("Totals",dict(tall))
    print("PASS: symbolic agreement through the endpoint, first omitted row different.")
    print("PASS: full U and C(X,3) separated for every independently enumerated pair.")


if __name__=="__main__":
    run()
