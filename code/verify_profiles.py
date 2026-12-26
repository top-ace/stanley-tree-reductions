"""Additional structural tests for the common-mass condition.

For each collision of the augmented high rows, strip the actual common
rooted types. Check every attainable residual mass after deleting k branches.
The symbolic variable Y is encoded by non-overlapping binary digits.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import sys

from verify_threshold import frames, mass, body, shifted, ordinary
from verify_T34 import add, mul, scale


@cache
def star(s, w):
    """Bag product when every component has value w, without normalization."""
    return mul(*((w * (1+w)**mass(d),) + star(d, w) for d in s))


def homogeneous(c, k, base):
    """Evaluate (1+w)^k c(w/(1+w)) at the integer w=base.

    The nonnegative coefficients of c are stored in base 'base'. Both
    encodings are injective since their coefficient sums are at most
    2^mass(pool), whereas base=2^(mass(pool)+3).
    """
    ans = 0
    j = 0
    while c:
        c, digit = divmod(c, base)
        assert j <= k
        ans += digit * base**j * (1+base)**(k-j)
        j += 1
    return ans


def tails(s):
    """Mass left after removing k heaviest trees, starting with k=0."""
    m = mass(s)
    yield m
    for a in sorted((mass(x)+1 for x in s), reverse=True):
        m -= a
        yield m


def compare(a, v, w):
    common = Counter(v) & Counter(w)
    g = mass(tuple(common.elements()))
    u = tuple((Counter(v)-common).elements())
    t = tuple((Counter(w)-common).elements())
    r = list(tails(u))
    s = list(tails(t))
    assert r[0] == s[0]
    assert g+4 < a
    if len(u) == len(t):
        assert g+5 < a
    for k in range(max(len(r),len(s))):
        i = r[k] if k<len(r) else 0
        j = s[k] if k<len(s) else 0
        assert i == j or max(i,j)+g+3 < a, (a,g,k,i,j,v,w)
    return a-g, max(len(r),len(s))


def witness(h):
    o = ()
    d = (o,o)
    e = (o,o,o)
    v = (d,) + (o,)*(h+2), ((e,) + (o,)*h,)
    w = (e,) + (o,)*(h+1), ((d,) + (o,)*(h+1),)
    m = h+6
    p, q = (tuple(sorted(l+r)) for l,r in (v,w))
    assert all(mass(s) == m-1 for s in v+w)
    assert mass(tuple((Counter(p)&Counter(q)).elements())) == m-5
    y = 3
    diff = add(body(p,y),scale(-1,body(q,y)))
    expected = scale(9,mul((2,1), *[(3,1)]*(h+1)))
    assert diff[:len(expected)] == expected and not any(diff[len(expected):])
    assert len(expected)-1 + 3 == m-1
    assert compare(m,p,q)[0] == 5
    if h <= 5:
        u, t = ordinary(v),ordinary(w)
        assert u != t and shifted(u,m,3) == shifted(t,m,3)
        from verify_T34 import mark
        a, b = (mark(s,2*m+1,3,1) for s in (u,t))
        assert sum(a)-sum(b) == 243*(4**h)
        assert mark(u,2*m+1,3,1,wipe=m)[m+1:] == mark(t,2*m+1,3,1,wipe=m)[m+1:]


def run(limit):
    if not __debug__:
        raise RuntimeError("run without -O")
    totals=Counter()
    print("n frames distinct_pools collisions residual_tests_min_to_max")
    for n in range(3,limit+1):
        d=defaultdict(set)
        normalized, unscaled = {}, {}
        count=0
        for a,c,l,r in frames(n):
            count+=1
            p=tuple(sorted(c+l+r))
            # Counts are at most 2^(n-3) for any coefficient. A single
            # evaluation therefore encodes all coefficients in Y exactly.
            y=1<<n
            start=max(0,a-3)
            if (a,p) not in normalized:
                b=body(p,y)
                u=star(p,y)
                assert len(u)==len(b)==n-2
                assert sum(u)==(1+y)**(n-3)
                assert u==tuple(homogeneous(v,n-3-i,y) for i,v in enumerate(b))
                normalized[a,p]=b[start:]
                unscaled[a,p]=u[start:]
            d[a,unscaled[a,p]].add(p)
        checks=collisions=0
        for (a,_),row in d.items():
            for x,z in combinations(row,2):
                assert normalized[a,x]==normalized[a,z]
                gap, k=compare(a,x,z)
                collisions+=1
                checks+=k
                if gap == 5:
                    totals["gap_five"]+=1
        print(n,count,sum(map(len,d.values())),collisions,checks,flush=True)
        totals.update(frames=count,distinct_pools=sum(map(len,d.values())),
                      collisions=collisions,comparisons=checks)
        body.cache_clear()
        star.cache_clear()
    for h in range(15):
        witness(h)
    print("totals",dict(totals))
    print("PASS: two symbolic encodings, residual masses, equal-count improvement, 15 sharpness examples")


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv)>1 else 19)
