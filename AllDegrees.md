# Rational zeros of forms on the weighted projective plane with weights 2, 3 and 5

*Research draft for review, 13 December 2026. This note includes a finite arithmetic check. It does not claim priority.*

## Abstract

For every prime power $q$ and every attainable positive degree we give an exact finite minimum for the number of nonzeros of a nonzero form on $\mathbb P(2,3,5)(\mathbb F_q)$. A product of binomials of weights five and six, times a monomial, always realizes the minimum. The proof counts nonzeros in two directions on a grid and on the coordinate lines. It reduces the remaining arithmetic to degrees at most 72 and nine elementary small-field estimates. The answer includes the three degrees in Example 4.5 of Nardi and San-José. A [separate short proof](LowDegrees.md) also classifies their maximizers.

## 1. Formula and construction

Set $X=\mathbb P(2,3,5)$, with coordinates $x,y,z$ in order of increasing weight. Let $e_q(d)$ denote the maximum number of rational zeros on $X$ of a **nonzero polynomial** of weighted degree $d$ over $\mathbb F_q$. The constant case gives $e_q(0)=0$ and there is no nonzero form of degree one. Write $[P]=1$ if $P$ holds and $0$ otherwise.

**Theorem.** Let $d\ge 2$. Take all nonnegative integers $u,v,k,\ell$ satisfying

$$
 2u+3v+5k+6\ell=d,\qquad k\le q,\quad \ell\le q-1,
 \qquad k>0\ \Longrightarrow\ u,v\ge1 .
$$

Define
$$
 D_q(d)=\min\left\{(q-k)(q-1-\ell)+q[u=0]+q[v=0]\right\}
$$
over those tuples. Then
$$
 e_q(d)=q^2+q+1-D_q(d).
$$

There is always a tuple with $k=\ell=0$. Given $k,\ell$ the remainder $r=d-5k-6\ell$ has a representation $2u+3v$ with $u,v\ge1$ precisely when $r\in R=\{5\}\cup\{7,8,\ldots\}$, by subtracting five. In this case keep just the zero-penalty option. Outside $R$ the only feasible choices are $k=0$ with $r=0,2,3,4,6$. They give two penalties at zero and one otherwise. This makes the minimum easy to compute.

The rational points split into four strata. Their parameters, in order, are
$$
\begin{array}{c|c|c}
 xy\ne0 &(s,t)=(z/(xy),y^2/x^3)&\mathbb F_q\times\mathbb F_q^\times\\
 y=0,\ x\ne0 & V=z^2/x^5 &\mathbb F_q\\
 x=0,\ y\ne0 & W=z^3/y^5 &\mathbb F_q\\
 x=y=0 & [0:0:1]&\text{one point}.
\end{array}
$$
For a proof using Frobenius-fixed geometric classes see [Coordinates](LowDegrees.md#coordinates). We count support, meaning the number of points at which the value is nonzero. It is independent of representatives.

Each tuple above is realized by the nonzero form
$$
 x^u y^v \prod_{\alpha\in S}(z-\alpha xy)
             \prod_{\beta\in T}(y^2-\beta x^3),
\qquad S\subseteq\mathbb F_q,\quad T\subseteq\mathbb F_q^\times,\quad
 |S|=k,\quad |T|=\ell .
$$
Its open support is the product in the formula for $D_q(d)$. On $y=0,x\ne0$ it contributes $q$ points precisely when $v=0$, since then $k=0$. The other boundary gives the analogous contribution. The last vertex is always a zero since $d>0$ and $k>0$ requires $uv>0$. Thus it remains to show that every nonzero form has support at least $D_q(d)$.

## 1a. Closed form

The finite minimum simplifies to a formula with two terms. Write $w_+=\max(w,0)$ and set
$
 L_0=\left\lfloor\frac{d-5}{6}\right\rfloor-[6\mid d],
 \quad M=\left\lfloor\frac{d-5}{5}\right\rfloor,\quad
 U=q(q-1-L_0)_+.
$
For $2\le d\le9$ we have $D_q(d)=U$. For $d\ge10$ we have
$
 D_q(d)=\min(U,V),\qquad
 V=\begin{cases}
    (q-M+1)_+(q-2)&d\equiv1\pmod5,\\
    (q-M)_+(q-1)&d\not\equiv1\pmod5 .
 \end{cases}
$

To see this, first take $k=0$. For a fixed $\ell$ subtract the number of missing exponents $[u=0]+[v=0]$ from $\ell$. Maximizing this adjusted count minimizes the cost. For $d=6n+i$, $0\le i<6$, the best adjusted counts before the cap $\ell\le q-1$ are
$
\begin{array}{c|rrrrrr}
 i&0&1&2&3&4&5\\\hline
 \text{best adjusted count}& n-2&n-1&n-1&n-1&n-1&n .
\end{array}
$
Indeed the least feasible remainders in order are $0,7,2,3,4,5$. Increasing a remainder by six loses one factor and saves at most one penalty. These counts equal $L_0$. For $L_0\ge0$ one can attain $\ell=L_0$ with both exponents positive, since the corresponding remainders are $12,7,8,9,10,5$. Decreasing $\ell$ further preserves positivity. For $L_0=-1$ the degree is $2,3,4$ or $6$, and $\ell=0$ suffices. This proves the capped answer $U$.

If $k>0$ then $d\ge10$ and $m=k+\ell\le M$. If $M>q$, take $k=q,\ell=0$ and positive residual exponents. Suppose $M\le q$. The cost is
$
 q(q-1-m)+k(1+\ell)\ \ge\ (q-m)(q-1),
$
since the difference is $(k-1)\ell$. If $d\not\equiv1\pmod5$, $k=M,\ell=0$ is feasible and optimal among these choices. Otherwise $d=5M+6$ and for $m=M$ the remainder is $6-\ell$, forcing $\ell=1$ and $k=M-1$. This gives $(q-M+1)(q-2)$, no larger than the lower bound for $m<M$. For $M=1$ this last construction uses $k=0$, which is already admitted in the overall minimum. This proves the closed form.

## 2. Splitting off the common roots

For a monomial $x^p y^h z^\nu$ set $A=p+\nu$, $B=h+\nu$. Then $2A+3B=d$. Over the active monomials let $a=\min A$ and $b=\min B$. The solutions on this line differ by integral multiples of $(-3,2)$. Thus for an integer $L\ge0$ we have
$$
 d=2a+3b+6L,\qquad A_i=a+3(L-i),\qquad B_i=b+2i,\qquad 0\le i\le L .
$$
Writing $c_{i\nu}$ for the coefficient with exponents $(A_i-\nu,B_i-\nu,\nu)$, let
$$
 F_i(s)=\sum_{\nu=0}^{\min(A_i,B_i)} c_{i\nu}s^\nu .
$$
The polynomials $F_0$ and $F_L$ are nonzero. On $xy\ne0$ our form is
$$
 f=x^{a+3L}y^b P_s(t),\qquad P_s(t)=\sum_{i=0}^L F_i(s)t^i.
$$

Let $K$ be the number of common roots in $\mathbb F_q$ of the $F_i$. Then $K\le\min(a,b)$ by the endpoint degrees. Write $\ell=\min(L,q-1)$ and $H=q-1-\ell$. At least $(q-K)H$ open points belong to the support, by the root bound in $t$.

* If $a,b>K$, use $k=K$, $u=a-K+3(L-\ell)$ and $v=b-K$. This tuple realizes the lower bound.
* Suppose $K>0$ and $b=K$. The degree of $F_0$ is exactly $K$, so $c_{0K}\ne0$. On $y=0,xz\ne0$ only terms with $\nu=K+2i$ survive. Dividing the restriction by $x^{a+3L-K}z^K$ gives a polynomial in $V$ of degree at most $L$ and nonzero constant term. It contributes at least $H$ more points. For $a=K$ instead, the boundary $x=0,yz\ne0$ works by dividing by $y^{b+2L-K}z^K$ and using $W$. In either case choose $k=K-1$, $u=a-k+3(L-\ell)$ and $v=b-k$. Its cost is $(q-K+1)H$.

It remains to consider $K=0$. If $2a+3b\in R$, taking $k=0$ and the same $\ell$ gives a remainder in $R$ and cost $qH$. Otherwise $(a,b)$ belongs to
$$
 \mathcal E=\{(0,0),(1,0),(2,0),(3,0),(0,1),(0,2)\}.
$$
For $L\ge12$ choose instead $k=\min(q,L+1)$ and $\ell=0$. Here $d-5k\ge L-5\ge7$ and $(q-k)(q-1)\le qH$. Indeed it is zero if $k=q$, and for $k=L+1$ the difference $qH-(q-k)(q-1)$ is $q-1-L$. We are left with $\mathcal E$ and $0\le L\le11$, hence $d\le72$.

## 3. A second count and the boundary

Let $j$ be the highest exponent of $z$, $r=d-5j$ and $g_j(x,y)$ the nonzero coefficient of $z^j$. Necessarily $r\ge0$ and $r\ne1$. Put
$$
 h=\lfloor r/6\rfloor-[r\equiv1\pmod6].
$$
There are $h+1$ nonnegative solutions of $2p+3m=r$. Indeed $0\le m\le\lfloor r/3\rfloor$ with the parity of $r$. Hence on the open stratum, after removing a nonvanishing monomial, $g_j$ is a nonzero polynomial of degree at most $h$ in $t$. For each $t$ where this coefficient survives, at most $j$ values of $s$ can be roots. With $z_+=\max(z,0)$, the open support is at least
$$
 \max\{P_1,P_2\},\qquad P_1=q(q-1-L)_+,\quad P_2=(q-j)_+(q-1-h)_+ .
$$

Add the following lower bound $C=C_y+C_x+[r=0,\ j>0]$ from the disjoint boundaries and the vertex.
$$
 C_y=\begin{cases}
 \max(1,q-\min(L,\lfloor j/2\rfloor)) & b=0,\\
 (q-1-\lfloor j/2\rfloor)_+ & b>0,\ j>0,\ r\in\{0,2,4\},\\
 0 & \text{otherwise},
 \end{cases}
$$
$$
 C_x=\begin{cases}
 \max(1,q-\min(L,\lfloor j/3\rfloor)) & a=0,\\
 (q-1-\lfloor j/3\rfloor)_+ & a>0,\ j>0,\ r\in\{0,3\},\\
 0 & \text{otherwise}.
 \end{cases}
$$
For $b=0$, $F_0$ is a nonzero constant, so $f/x^{d/2}$ on $y=0,x\ne0$ is a polynomial in $V$ of degree at most $\min(L,\lfloor j/2\rfloor)$ nonzero at zero. If $b>0$ and $r\in\{0,2,4\}$, then $g_j$ is a scalar times $x^{r/2}$. On $y=0,xz\ne0$ this term survives. Dividing by that monomial times $z^j$ gives a nonzero polynomial in $1/V$ of degree at most $\lfloor j/2\rfloor$, since the surviving exponents differ by even integers. For $x=0$ use $W$ and the multiples of three instead. The vertex contributes one if $g_j$ is a nonzero constant.

## 4. Exact arithmetic reduction

We check $C+\max(P_1,P_2)\ge D_q(d)$ except in the nine rows of [Boundary.md](Boundary.md). That appendix gives a separate proof in every such row.

Here are the complete loop bounds and test, implemented in [reduction.py](reduction.py). No finite fields are constructed in this step.

1. Take $(a,b)\in\mathcal E$, $L=0,\ldots,11$ with $d=2a+3b+6L>0$, and $0\le j\le\lfloor d/5\rfloor$ with $d-5j\ne1$. This gives 553 tuples, including possibly unrealizable ones.
2. For each of $q=2,3,4,5,7,8,9,11,13$, evaluate both lower bounds and the minimum in Section 1. Of 4,977 comparisons the only failures are exactly the nine listed in the appendix.
3. For $q\ge16$, $j,k\le14$ and $h,\ell\le12$ in this range of degrees. All truncations stabilize, the tuple list is independent of $q$, and each $C+P_i$ and each achievable cost $M$ is a monic quadratic in $q$. For each of the 553 tuples there is a single $i$ and a single construction $M$ such that $A=C+P_i-M$ satisfies $A(17)\ge A(16)\ge0$. Both inequalities are checked with integers. Since $A$ is affine this proves the bound for all $q\ge16$.

Together with the [nine small-field arguments](Boundary.md) this proves the theorem. $\square$

## 5. Evaluation kernels and a table discrepancy

The minimum vanishes exactly when
$$
 d-5q\in R\quad\text{or}\quad d-6(q-1)\in R .
$$
Indeed zero cost forces $u,v>0$ and either $k=q$ or $\ell=q-1$. Adding a multiple of six or five to an element of $R$ keeps it in $R$. Conversely take the relevant full set of factors. The first degree with a nontrivial evaluation kernel is therefore $\min(5q+5,6q-1)$.

This kernel observation has an earlier explanation. The semigroup generated by $2,3,5$ is symmetric (its only gap is 1). The four binomials displayed by [Şahin, Proposition 5.10](https://arxiv.org/pdf/2207.01061#page=12) specialize to generators of degrees $6q-1,10q-3,15q-7,5q+5$. In particular the first degree follows directly from that description, and the following polynomial is a specialization of the fourth generator.

For example, already at $q=11,d=60$, the nonzero form
$$
 xy\bigl(z^{11}-z(xy)^{10}\bigr)
$$
vanishes on **all 133 points**. On $xy\ne0$ this follows from $s^{11}=s$, and the factor $xy$ handles the rest. This direct example is independent of the arithmetic reduction. The same point count holds in degrees $62,63,64$ after multiplying by $x,y,x^2$, respectively. At $q=7,d=40$ the same construction with exponent seven gives $57$ zeros, even though the preprint reports $51$. The intervals printed in [arXiv:2507.22597, Table 1(c)](https://arxiv.org/pdf/2507.22597#page=15) for the four indicated degrees at $q=11$ have upper endpoint 128. The stated injectivity assumption fails here. In particular the minimum distance of a code, which excludes the zero word, must be distinguished from $D_q(d)$, which only excludes the zero polynomial. We make no assertion about the minimum distance in degrees with a nonzero kernel.

## References and scope

- J. Nardi and R. San-José, [Maximum number of zeroes of polynomials on weighted projective spaces over a finite field](https://arxiv.org/abs/2507.22597), Example 4.5 and Table 1. [Journal DOI](https://doi.org/10.1112/blms.70417). The five entries above also occur in Table 1(b,c) of the journal version.
- M. Şahin, [Computing vanishing ideals for toric codes](https://arxiv.org/abs/2207.01061), Proposition 5.10.
- J. Nardi and R. San-José, [Structure of weighted projective Reed-Muller codes](https://arxiv.org/abs/2603.24397), for related code bounds.

OpenAI ChatGPT/Codex contributed to the mathematical arguments, search, writing and computations. This is a proposed proof for independent review. The all-degree argument combines the written mathematics here and in the appendices with a reproducible arithmetic check.
