module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-!
A specialization of the fourth generator in Şahin, Proposition 5.10.
The two monomials of xy z^q − x^q y^q z have weight 5q+5.
We use the pointwise polynomial evaluation, independent of any convention
about weighted representatives. We also check nonzeroness in the ring.
-/

namespace Plane235
open MvPolynomial

variable (K : Type) [Field K] [Fintype K]

noncomputable def kernelForm (q : ℕ) : MvPolynomial (Fin 3) K :=
  X 0 * X 1 * X 2 ^ q - X 0 ^ q * X 1 ^ q * X 2

theorem kernel_eval (f : Fin 3 → K) :
    eval f (kernelForm K (Fintype.card K)) = 0 := by
  simp [kernelForm, FiniteField.pow_card]

omit [Fintype K] in
theorem kernel_ne (q : ℕ) (hq : 1 < q) :
    kernelForm K q ≠ 0 := by
  intro h
  let f : Fin 3 → Polynomial K := fun i => if i = 2 then Polynomial.X else 1
  have he := congrArg (eval₂Hom Polynomial.C f) h
  have hpow : (Polynomial.X : Polynomial K) ^ q = Polynomial.X := by
    apply sub_eq_zero.mp
    simp only [kernelForm, map_sub, map_mul, map_pow, map_zero, eval₂Hom_X'] at he
    simpa [f] using he
  have hd := congrArg Polynomial.natDegree hpow
  simp at hd
  omega

theorem weights (q : ℕ) : 2 + 3 + 5*q = 5*q + 5 ∧ 2*q + 3*q + 5 = 5*q + 5 := by
  omega

#print axioms kernel_eval
#print axioms kernel_ne
end Plane235
