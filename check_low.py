"""Direct finite checks for LowDegrees.md. Python standard library only."""
from itertools import product
from math import comb

# Elements are polynomials in u, encoded in base p from the constant term.
# For extension fields use u^m = sum(rel[i]*u^i).
FIELDS = [(2,(0,)),(3,(0,)),(2,(1,1)),(5,(0,)),(7,(0,)),
          (2,(1,1,0)),(3,(2,0)),(11,(0,))]


def require(test):
    if not test:
        raise ArithmeticError("verification failed")


def tables(p,rel):
    m = len(rel)
    values = range(p**m)
    def coeff(x):
        return [(x//p**i)%p for i in range(m)]
    def code(xs):
        return sum((x%p)*p**i for i,x in enumerate(xs[:m]))
    def add(x,y):
        return code([a+b for a,b in zip(coeff(x),coeff(y))])
    def mul(x,y):
        terms = [0]*(2*m-1)
        for i,a in enumerate(coeff(x)):
            for j,b in enumerate(coeff(y)):
                terms[i+j] += a*b
        for n in range(2*m-2,m-1,-1):
            for i,b in enumerate(rel):
                terms[n-m+i] += terms[n]*b
        return code(terms)
    plus = [[add(a,b) for b in values] for a in values]
    times = [[mul(a,b) for b in values] for a in values]
    require(all(sorted(row)==list(values) for row in times[1:]))
    return plus,times


def forms(q,size):
    for pivot in range(size):
        for tail in product(range(q),repeat=size-1-pivot):
            yield (0,)*pivot+(1,)+tail


def check(p,rel):
    add,mul = tables(p,rel)
    q = len(add)
    neg = [row.index(0) for row in add]

    # Direct representatives by quotienting weighted F_q^* orbits on
    # non-singleton supports. Each singleton gives one geometric point.
    points = [(1,0,0),(0,1,0),(0,0,1)]
    visited = set()
    powers = [[1] for _ in range(q)]
    for a in range(q):
        for _ in range(6):
            powers[a].append(mul[a][powers[a][-1]])
    for point in product(range(q),repeat=3):
        if point in visited or sum(x!=0 for x in point)<2:
            continue
        points.append(point)
        for a in range(1,q):
            visited.add(tuple(mul[x][powers[a][e]] for x,e in zip(point,(2,3,5))))
    require(len(points) == q*q+q+1)
    monomials = {
        7:[(2,1,0),(1,0,1)],
        10:[(5,0,0),(2,2,0),(1,1,1),(0,0,2)],
        12:[(6,0,0),(3,2,0),(0,4,0),(2,1,1),(1,0,2)]}
    for d,mons in monomials.items():
        expected = {ex for ex in product(range(7),range(5),range(3))
                    if sum(a*b for a,b in zip(ex,(2,3,5)))==d}
        require(set(mons)==expected)

        def monomial(pt,ex):
            v=1
            for x,e in zip(pt,ex):
                v=mul[v][powers[x][e]]
            return v
        rows = [[monomial(pt,ex) for ex in mons] for pt in points]

        def normalize(a):
            first=next(x for x in a if x)
            return tuple(mul[mul[first].index(1)][x] for x in a)

        if d==7:
            maximizers=set(forms(q,2))
        elif d==10:
            maximizers={normalize((0,neg[a],1,0)) for a in range(q)}
        else:
            maximizers={normalize((0,neg[a],0,1,0)) for a in range(q)}
            for a in range(q):
                for b in range(a):
                    maximizers.add(normalize((0,mul[a][b],0,neg[add[a][b]],1)))
            if q==2:
                maximizers.add((1,1,0,1,1))
        require(len(maximizers)=={7:q+1,10:q,12:q+comb(q,2)+int(q==2)}[d])

        bound=2*q+1 if d==7 else 3*q
        seen=set()
        count=0
        for f in forms(q,len(mons)):
            zeros=0
            for row in rows:
                val=0
                for c,u in zip(f,row):
                    val=add[val][mul[c][u]]
                zeros+=val==0
            require(zeros<=bound)
            if zeros==bound:
                seen.add(f)
            count+=1
        require(seen==maximizers)
        print(f"q={q:2}, d={d:2}, forms={count:5}, maximum={bound:2}, maximizers={len(seen):2}")


if __name__=="__main__":
    for field in FIELDS:
        check(*field)
    print("PASS. Every maximizing form agrees with the classification.")
