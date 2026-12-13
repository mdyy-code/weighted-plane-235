# Rational zeros on the weighted projective plane with weights 2, 3 and 5

[Eight-page paper](Plane235.pdf) · [TeX source](Plane235.tex) · [All degrees](AllDegrees.md) · [Nine small-field estimates](Boundary.md) · [Low degrees and equality cases](LowDegrees.md)

We propose an exact formula for the maximum $e_q(d)$ of rational zeros of a nonzero weighted homogeneous form on $\mathbb P(2,3,5)$ over $\mathbb F_q$. It gives
$$
 e_q(7)=2q+1,\qquad e_q(10)=e_q(12)=3q
$$
for every prime power $q$, answering the question in [Nardi and San-José, Example 4.5](https://doi.org/10.1112/blms.70417). The [short proof](LowDegrees.md) classifies all extremal forms, including an additional form in degree 12 over $\mathbb F_2$.

## Formula in every positive attainable degree

For $d\ge2$, let $x_+=\max(x,0)$ and use brackets for an indicator. Set
$$
 N=\left\lfloor\frac{d-5}{6}\right\rfloor-[6\mid d],\qquad
 M=\left\lfloor\frac{d-5}{5}\right\rfloor,\qquad
 A=q(q-1-N)_+.
$$
For $d\ge10$ also set
$$
 B=\begin{cases}
 (q-M)_+(q-1)& d\not\equiv1\pmod 5,\\
 (q-M+1)_+(q-2)& d\equiv1\pmod 5 .
 \end{cases}
$$
Then
$$
 e_q(d)=q^2+q+1-\begin{cases}A&2\le d\le9,\\ \min(A,B)&d\ge10.\end{cases}
$$

A monomial times a product of factors $z-\alpha xy$ and $y^2-\beta x^3$ always achieves the bound. For the upper bound we count support along the two directions of the grid on $xy\ne0$ and on the two boundary lines. The proof includes an exact finite inequality check and separate arguments for nine residual cases.

## A check on Table 1

The nonzero polynomial $xy(z^q-z(xy)^{q-1})$ has degree $5q+5$ and vanishes at every rational point. This is the fourth generator of [Şahin, Proposition 5.10](https://arxiv.org/pdf/2207.01061#page=12) specialized to these weights. The observation gives a direct check of five entries of [Nardi and San-José, Table 1](https://arxiv.org/pdf/2507.22597#page=15), independently of our full formula.

| $q$ | $d$ | Value or upper endpoint in Table 1 | Number of zeros attained |
|---:|---|---:|---:|
| 7 | 40 | 51 | 57 |
| 11 | 60 | 128 | 133 |
| 11 | 62, 63, 64 | 128 | 133 each |

In the last row use the multiples by $x,y,x^2$. A nonzero form can evaluate to the zero word. Our result concerns the number of zeros of forms. It determines minimum distance only in injective degrees.

## Reproduce

With Python 3.10 or later, no external Python packages are required.

~~~sh
python reduction.py
python check_low.py
python -c "from reduction import maximum; print(maximum(7,40), maximum(11,60))"
~~~

With Git and elan installed, run the following from the project root. Lean 4.36.0 and the Mathlib revision are pinned.

~~~sh
lake exe cache get Mathlib.FieldTheory.Finite.Basic Mathlib.Algebra.MvPolynomial.Eval Mathlib.Tactic.LinearCombination Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases
lake build
~~~

| File | What Lean checks |
|---|---|
| [Extremal.lean](Extremal.lean) | In the explicit coefficient and point parameterizations, both the upper bounds and witnesses for degrees 7, 10 and 12 over arbitrary finite fields. These theorems use only standard Lean axioms. The parameters $A,B,D,E$ in degree 10 correspond to $A,B,C,D$ in the short note. |
| [Representatives.lean](Representatives.lean) | Exhaustion of the possible monomial exponents in the three degrees and direct evaluation at the four strata of representatives. The combined theorem `Weighted235.Low.lowDegrees` uses only standard Lean axioms. |
| [KernelForm.lean](KernelForm.lean) | The displayed polynomial is nonzero and evaluates to zero on every triple over the field. Standard Lean axioms only. |
| [Reduction.lean](Reduction.lean) | The finite inequality checks in Section 4 of the long note, with actual exponent tuples and one `native_decide` computation. The latter adds trust in Lean's native compiler and runtime. |

The bijection between geometric rational points and the representatives, the passage from an arbitrary weighted polynomial to the explicit coefficient forms, the full equality classification and the all-degree geometric argument remain written mathematics. The all-degree theorem has **not** been fully formalized. The [Python verification](reduction.py) and the Lean arithmetic check use different enumerations.

Research draft, 13 December 2026. OpenAI ChatGPT/Codex contributed to problem selection, mathematical reasoning, implementation and writing. This work has not been peer reviewed. No priority claim is made.
