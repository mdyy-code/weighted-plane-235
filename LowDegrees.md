# Three extremal degrees on the weighted plane $\mathbb P(2,3,5)$

*AI-assisted research note for independent review. This proof is unconditional. No priority or peer-review claim is made.*

## The statement

In [Nardi and San-José, *Maximum number of zeroes of polynomials on weighted projective spaces over a finite field*, §4.2, Example 4.5](https://arxiv.org/pdf/2507.22597#page=14), also [published in the Bulletin of the London Mathematical Society](https://doi.org/10.1112/blms.70417), a conjecture asks for the largest number of rational zeros of a nonzero weighted homogeneous polynomial of degree $7,10$ or $12$ with weights $2,3,5$.

**Theorem.** For every prime power $q$ the conjectured values hold. The following table also gives all maximizers up to nonzero scalar multiples in $\mathbb F_q[x,y,z]$ with weights $2,3,5$ respectively. Parameters are in $\mathbb F_q$.

| Degree | Maximum | Maximizers for all $q$ |
|---|---:|---|
| 7 | $2q+1$ | Every nonzero $x(Axy+Bz)$ |
| 10 | $3q$ | $xy(z-\alpha xy)$ |
| 12 | $3q$ | $x^2y(z-\alpha xy)$ or $x(z-\alpha xy)(z-\beta xy)$ with $\alpha\ne\beta$ |

For $q=2$ and $d=12$ there is exactly one additional maximizer,
$$
 x^6+x^3 y^2+x^2yz+xz^2 .
$$

## Coordinates

Consider the rational points of the weighted projective space as Frobenius-fixed classes of nonzero geometric triples under
$$
 (x,y,z)\longmapsto(\lambda^2 x,\lambda^3 y,\lambda^5 z).
$$
We work with the following disjoint strata. On $xy\ne0$ the two invariants
$$
 t=y^2/x^3\in\mathbb F_q^\times,\qquad s=z/(xy)\in\mathbb F_q
$$
parametrize the rational points bijectively. Indeed scaling by $\lambda=x/y$ gives the unique normalized triple $(1/t,1/t,s/t^2)$. Thus the open stratum has $q(q-1)$ points.

On $x=0$ the invariant $z^3/y^5$ for $y\ne0$ gives $q$ points, and there is one further point $[0:0:1]$. On $y=0,x\ne0$ we have $q$ points with parameter $v=z^2/x^5$. These parametrizations hold without any assumption on $q-1$. In fact for two coordinates $a,b$ of coprime positive weights $m,n$ with $a\ne0$, the invariant $b^m/a^n$ classifies geometric classes. When both entries are nonzero and two pairs have the same invariant, their ratios $u,w$ obey $w^m=u^n$. For $mi+nj=1$ the scalar $u^i w^j$ has powers $u,w$ of orders $m,n$ respectively. All nonzero invariant values $v$ have representatives $(v^{-j},v^i)$, and $v=0$ corresponds to the single class with $b=0$. Frobenius acts on the invariant by its usual field action. In particular the total number of points is $q^2+q+1$.

## Degree 7

The available monomials give exactly $x(Axy+Bz)$. There are always $q+1$ zeros on $x=0$. If $B=0$, all $q$ points on $y=0,x\ne0$ also vanish and no others do. If $B\ne0$, the second stratum contributes one point with $v=0$, and the open stratum contributes $q-1$ points with $s=-A/B$. The count is always $2q+1$.

## Degree 10

Write the polynomial in the form
$$
 f=A x^5+B x^2y^2+Cxyz+Dz^2.
$$
The open-stratum equation is $A+t(B+Cs+Ds^2)=0$. The boundary $x=0$ contributes $q+1$ points if $D=0$ and one otherwise. On $y=0,x\ne0$ we must have $A+Dv=0$.

If $A\ne0$, for each $s$ there is at most one $t$. With $D=0$ the total is at most $2q+1$, and with $D\ne0$ it is at most $q+2$. Both are strictly below $3q$. If $A=0,D\ne0$, the polynomial in $s$ has at most two roots, giving a total at most $2(q-1)+2=2q$.

When $A=D=0$, both boundaries vanish and give $2q+1$ points. One more set of $q-1$ points is obtained exactly if $C\ne0$. The maximizing forms are precisely those in the table.

## Degree 12

All polynomials have the form
$$
 f=Ax^6+Bx^3y^2+Cy^4+Dx^2yz+Exz^2.
$$
The open-stratum equation and the second boundary equation are
$$
 A+t(B+Ds+Es^2)+Ct^2=0,\qquad A+Ev=0,
$$
respectively. The boundary $x=0$ contributes $q+1$ points if $C=0$ and one otherwise.

If $C\ne0$ and $A=0$, dividing the open-stratum equation by $t$ determines at most one $t$ for each $s$, and the total is at most $2q+1$. If $AC\ne0$, each $s$ gives at most $\min(2,q-1)$ choices of $t$ and the two boundaries contribute at most two points. This yields fewer than $3q$ points even for $q=2$.

If $C=0$ and $A\ne0$, there are at most $q$ open zeros and at most $q+2$ boundary zeros. Equality with $3q$ requires $q=2$, $E\ne0$, and $B+Ds+Es^2$ nonzero for both $s=0,1$. These requirements force $A=B=D=E=1$. Conversely those values give exactly six zeros.

It remains to set $A=C=0$. If $E=0$, the boundaries give $2q+1$ points and the open equation $B+Ds=0$ adds $q-1$ points exactly if $D\ne0$. If $E\ne0$, the boundaries give $q+2$ points. The open equation $B+Ds+Es^2=0$ gives at most $2(q-1)$ further points, with equality exactly if there are two distinct roots in the ground field. These are precisely the two degree-12 families in the table. $\square$

## Counts

The numbers of extremal polynomials up to scalar in the three degrees are $q+1$, $q$ and $q+\binom{q}{2}+\mathbf 1_{q=2}$ respectively. These count forms rather than isomorphism types of zero sets.

The finite verifier [check_low.py](check_low.py) enumerates all forms up to scalar and checks the classification by evaluating at a full set of rational representatives. Run `python check_low.py` with Python 3.10 or later. The general argument above does not assume any results about code minimum distances or bounds for other weights.
