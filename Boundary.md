# Nine boundary estimates for $\mathbb P(2,3,5)$

This note proves the remaining small-field bounds in the weighted-plane argument. Weight counts points where the form does **not** vanish. No exhaustive search is required.

## Hypotheses and coordinates

Let $x,y,z$ have weights $2,3,5$. Write $d=2a+3b+6L$ and suppose the form has the expansion
$$
 f=\sum_{i=0}^{L}\sum_{\nu=0}^{m_i} c_{i\nu}
 x^{A_i-\nu} y^{B_i-\nu} z^\nu,\qquad
 A_i=a+3(L-i),\quad B_i=b+2i,\quad m_i=\min(A_i,B_i).
$$
Put $F_i(s)=\sum_\nu c_{i\nu}s^\nu$. Both endpoint polynomials $F_0,F_L$ are assumed nonzero. The width $L$ is the difference of the two active extreme indices after reindexing, not necessarily the width of the monomial space in degree $d$. Write $j=\max_i\deg F_i$ over nonzero coefficients. On $xy\ne0$ the coordinates $t=y^2/x^3\in\mathbb F_q^\times$ and $s=z/(xy)\in\mathbb F_q$ are bijective, and the test for nonvanishing is
$$
 P_s(t)=\sum_{i=0}^L F_i(s)t^i\ne0.
$$
A *column* fixes $s$ and varies $t$. Write $w_{\rm op}$ for the weight on this open stratum. In each case $a=0$ or $b=0$, so one endpoint is a nonzero constant. In particular the number $K$ of common field roots of the $F_i$ is zero.

We prove the lower bound $D$ on the total weight in each row. The last column is a lower bound $B$ on the weight along the boundary guaranteed by the constant endpoint.

| $q$ | $d$ | $j$ | $a$ | $b$ | $L$ | $(m_0,\ldots,m_L)$ | $D$ | $B$ |
|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 4 | 22 | 4 | 2 | 0 | 3 | $0,2,4,2$ | 3 | 2 |
| 4 | 24 | 4 | 3 | 0 | 3 | $0,2,4,3$ | 3 | 2 |
| 7 | 32 | 6 | 1 | 0 | 5 | $0,2,4,6,4,1$ | 12 | 4 |
| 7 | 34 | 6 | 2 | 0 | 5 | $0,2,4,6,5,2$ | 12 | 4 |
| 8 | 44 | 8 | 1 | 0 | 7 | $0,2,4,6,8,7,4,1$ | 7 | 4 |
| 8 | 46 | 8 | 2 | 0 | 7 | $0,2,4,6,8,8,5,2$ | 6 | 4 |
| 9 | 44 | 8 | 1 | 0 | 7 | $0,2,4,6,8,7,4,1$ | 16 | 5 |
| 9 | 51 | 9 | 0 | 1 | 8 | $1,3,5,7,9,9,6,3,0$ | 7 | 6 |
| 11 | 56 | 10 | 1 | 0 | 9 | $0,2,4,6,8,10,10,7,4,1$ | 18 | 6 |

**Boundary bound.** If $b=0$, on $y=0,x\ne0$ use $v=z^2/x^5\in\mathbb F_q$. Exactly the terms with $\nu=2i$ can survive. Dividing by $x^{d/2}$ gives
$$
 \sum_{i=0}^L c_{i,2i}\,v^i.
$$
We interpret a coefficient outside its stated range as zero. This polynomial has nonzero constant term $F_0$ and degree at most $\lfloor j/2\rfloor$. Thus $B=q-\lfloor j/2\rfloor$ works whether or not the highest $z$-degree term survives on this boundary. Similarly, if $a=0$, on $x=0,y\ne0$ use $w=z^3/y^5\in\mathbb F_q$. Dividing by $y^{d/3}$ yields
$$
 \sum_{i=0}^L c_{i,3(L-i)}\,w^{L-i}.
$$
Its constant term $F_L$ is nonzero, so $B=q-\lfloor j/3\rfloor$ suffices. These parametrizations use the coprimality of the respective two weights, as explained in [the low-degree proof](LowDegrees.md).

## The case $L=q-2$

Assume the weight is below $D$, hence $w_{\rm op}\le D-1-B$. Divide by $F_0$ to arrange $F_0=1$. Every column has at least one supported point, since $\deg P_s\le q-2$ and its constant term is nonzero. The table forces every column to have weight one, with at most one exception of weight two when $(q,d)=(9,44)$.

In a column supported only at $\theta\in\mathbb F_q^\times$, the unique polynomial of degree at most $q-2$ with constant coefficient one and the required zeros is $\sum_{i=0}^{q-2}(t/\theta)^i$. Thus $F_i(s)=F_1(s)^i$ and $F_1(s)F_L(s)=1$. The polynomial $F_1 F_L-1$ has degree at most four and at least $q-1>4$ roots. Consequently $F_1,F_L$ are nonzero constants. Every $F_i$ equals the constant $F_1^i$ on all columns of weight one. The degree bounds therefore force $F_i$ to be constant, with the sole possible exception of $F_4$ at $(q,d)=(9,44)$.

In that exceptional case, if $F_4$ changes at the last column, then this column differs from the fixed weight-one column by $ct^4$ with $c\ne0$. Its weight is at least $q-2=7$, contradicting the bound of two. Thus all $F_i$ are constant and $j=0$, a contradiction.

## The case $L=q-1$

Again assume the weight is below $D$. For $(4,22)$ and $(4,24)$ the preceding boundary bound gives $w_{\rm op}=0$. For $(8,44),(8,46),(9,51)$ it gives $w_{\rm op}\le2$. There are at least $q-2$ zero columns. Since $t^{q-1}=1$ on the open stratum, each of the polynomials $F_0+F_L,F_1,\ldots,F_{L-1}$ vanishes on their $s$-parameters. By the degree list at $q=8,9$, only $F_3,F_4,F_5$ can survive as functions. A nonzero column would then have weight at least $q-3$ by dividing by $t^3$. Thus the entire open stratum vanishes in all five cases.

Now $F_0+F_L$ is identically zero, and each interior $F_i$ is a scalar multiple of $s^q-s$, since its degree is at most $q$ and it has $q$ roots. The endpoint polynomials are constants since at least one has degree bound zero. The chosen boundary restriction has no contributions of intermediate degrees in $z$. Indeed, an interior term of $z$-degree 1 would require $A_i=1$ or $B_i=1$ to survive at a boundary, impossible for $0<i<L$.

On the chosen boundary at $q=4,8$, the resulting polynomial is $A+B'v^{q/2}$ with $A\ne0$, and at $q=9$ it is $A+B'w^{q/3}$ with $A\ne0$. This includes $B'=0$. The power maps are field automorphisms, so there is at most one zero. The boundary alone supplies at least $q-1\ge D$ supported points, the desired contradiction. $\square$

