module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped Classical
open Finset

/-!
Direct counting in the parameter spaces of LowDegrees.md.
The representatives and the homogeneous monomial lists are justified on paper.
All point counts below are over an arbitrary finite field.
-/
namespace Weighted235.Low
variable {K : Type*} [Field K] [Fintype K]

def nz (K : Type*) [Field K] [Fintype K] : Finset K := univ.erase 0

def rootsIn (U : Finset K) (f : K → K) : ℕ := (U.filter fun x => f x = 0).card

def grid (f : K → K → K) : ℕ := ∑ s : K, rootsIn (nz K) (f s)

omit [Fintype K] in
theorem roots_one (U : Finset K) (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    rootsIn U (fun x => a + b*x) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have hx' : a + b*x = 0 := (mem_filter.mp hx).2
  have hy' : a + b*y = 0 := (mem_filter.mp hy).2
  by_cases hb : b = 0
  · simp [hb] at hx'
    exact ((h.resolve_right (not_not_intro hb)) hx').elim
  · exact mul_left_cancel₀ hb (add_left_cancel (hx'.trans hy'.symm))

omit [Fintype K] in
theorem roots_two (U : Finset K) (a b c : K) (hc : c ≠ 0) :
    rootsIn U (fun x => a+b*x+c*x^2) ≤ 2 := by
  let S := U.filter fun x => a+b*x+c*x^2=0
  change S.card ≤ 2
  by_cases hs : S.Nonempty
  · obtain ⟨r,hr⟩ := hs
    have hr' : a+b*r+c*r^2=0 := (mem_filter.mp hr).2
    have fac : ∀ x ∈ S.erase r, b+c*(x+r) = 0 := by
      intro x hx
      obtain ⟨hne,hm⟩ := mem_erase.mp hx
      have hx' : a+b*x+c*x^2=0 := (mem_filter.mp hm).2
      have he : (x-r)*(b+c*(x+r)) = 0 := by linear_combination hx' - hr'
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
    have h1 : (S.erase r).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact add_right_cancel (mul_left_cancel₀ hc
        (add_left_cancel ((fac x hx).trans (fac y hy).symm)))
    have he := card_erase_add_one hr
    omega
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    omega

theorem grid_le (f : K → K → K) (d : ℕ)
    (h : ∀ s : K, rootsIn (nz K) (f s) ≤ d) :
    grid f ≤ Fintype.card K * d := by
  simpa [grid] using sum_le_card_nsmul (univ : Finset K)
    (fun s => rootsIn (nz K) (f s)) d (fun s _ => h s)

theorem grid_mul (f : K → K) :
    grid (fun s t => t * f s) = rootsIn univ f * (Fintype.card K - 1) := by
  have h : ∀ s : K, rootsIn (nz K) (fun t => t * f s) =
      if f s = 0 then Fintype.card K - 1 else 0 := by
    intro s
    by_cases hs : f s = 0
    · simp [hs, rootsIn, nz]
    · have he : (nz K).filter (fun t => t * f s = 0) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx
        exact mul_ne_zero (mem_erase.mp hx).1 hs
      simp only [rootsIn, he, card_empty, ite_eq_right hs]
  unfold grid
  simp_rw [h]
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

theorem grid_one (g : K → K) (c : K) (hc : c ≠ 0) :
    grid (fun s t => t * g s + c*t^2) ≤ Fintype.card K := by
  suffices grid (fun s t => t * g s + c*t^2) ≤ Fintype.card K * 1 by simpa
  apply grid_le
  intro s
  refine le_trans (card_le_card ?_) (roots_one (nz K) (g s) c (.inr hc))
  intro t ht
  obtain ⟨hm,he⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hm, ?_⟩
  have ht' : t * (g s+c*t) = 0 := by
    change t * g s + c*t^2=0 at he
    linear_combination he
  exact (mul_eq_zero.mp ht').resolve_left (mem_erase.mp hm).1

/-- On xy ≠ 0 the input is (s,t) with t ≠ 0. On y = 0, x ≠ 0 use v.
The x = 0 stratum, including the vertex, has q+1 zeros for X = 0
and one otherwise. In weight 10 set C = 0 and X = E. In weight 12 set X = C. -/
def common (A B C D E X : K) : ℕ :=
  grid (fun s t => A + t * (B+D*s+E*s^2) + C*t^2) +
  rootsIn univ (fun v => A+E*v) + 1 + if X=0 then Fintype.card K else 0

def zeros10 (A B D E : K) := common A B 0 D E E

def zeros12 (A B C D E : K) := common A B C D E C

theorem common_le (A B C D E X : K)
    (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0)
    (hx : X = 0 → C = 0) :
    common A B C D E X ≤ 3 * Fintype.card K := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hv : rootsIn univ (fun v => A+E*v) ≤ Fintype.card K := by
    simpa only [rootsIn, card_univ] using
      card_filter_le (univ : Finset K) (fun v => A+E*v=0)
  unfold common
  by_cases hc : C = 0
  · subst C
    simp only [zero_mul,add_zero]
    by_cases ha : A = 0
    · subst A
      simp only [zero_add,grid_mul]
      by_cases he : E = 0
      · subst E
        have hbd : B ≠ 0 ∨ D ≠ 0 := by simpa using h
        have hr := roots_one (univ : Finset K) B D hbd
        have hm := Nat.mul_le_mul_right (Fintype.card K - 1) hr
        simp only [zero_mul,add_zero] at hv ⊢
        split <;> omega
      · have hr := roots_two (univ : Finset K) B D E he
        have hm := Nat.mul_le_mul_right (Fintype.card K - 1) hr
        have hv' := roots_one (univ : Finset K) 0 E (.inr he)
        simp only [zero_add] at hv'
        split <;> omega
    · have hbound : grid (fun s t => A + t*(B+D*s+E*s^2)) ≤ Fintype.card K * 1 := by
        apply grid_le
        intro s
        have hr := roots_one (nz K) A (B+D*s+E*s^2) (.inl ha)
        simpa only [mul_comm (B+D*s+E*s^2)] using hr
      have hv' := roots_one (univ : Finset K) A E (.inl ha)
      split <;> omega
  · have hn : X ≠ 0 := fun ex => hc (hx ex)
    rw [ite_eq_right hn]
    by_cases ha : A = 0
    · subst A
      simp only [zero_add] at hv ⊢
      have hg := grid_one (fun s => B+D*s+E*s^2) C hc
      omega
    · have hbound : grid (fun s t => A+t*(B+D*s+E*s^2)+C*t^2) ≤
          Fintype.card K * 2 := by
        apply grid_le
        intro s
        have hr := roots_two (nz K) A (B+D*s+E*s^2) C hc
        simpa only [mul_comm (B+D*s+E*s^2)] using hr
      have hv' := roots_one (univ : Finset K) A E (.inl ha)
      omega

theorem common_attained (K : Type*) [Field K] [Fintype K] :
    common (0 : K) 0 0 1 0 0 = 3 * Fintype.card K := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  unfold common
  simp only [zero_mul,one_mul,add_zero,zero_add,grid_mul]
  have he : (univ.filter fun x : K => x = 0) = {0} := by ext x; simp
  simp [rootsIn, he]
  omega

theorem degree10 (K : Type*) [Field K] [Fintype K] :
    (∀ A B D E : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0) →
      zeros10 A B D E ≤ 3 * Fintype.card K) ∧
    zeros10 (0 : K) 0 1 0 = 3 * Fintype.card K := by
  constructor
  · intro A B D E h
    exact common_le A B 0 D E E (by simpa using h) (fun _ => rfl)
  · exact common_attained K

theorem degree12 (K : Type*) [Field K] [Fintype K] :
    (∀ A B C D E : K, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0) →
      zeros12 A B C D E ≤ 3 * Fintype.card K) ∧
    zeros12 (0 : K) 0 0 1 0 = 3 * Fintype.card K := by
  constructor
  · intro A B C D E h
    exact common_le A B C D E C h (fun e => e)
  · exact common_attained K

/-- Weight 7 has equation x(Axy+Bz) = 0.
The entire x = 0 stratum contributes q+1.
On y = 0, x ≠ 0 the equation becomes Bz = 0. -/
def zeros7 (A B : K) : ℕ :=
  rootsIn univ (fun s => A+B*s) * (Fintype.card K - 1) +
  Fintype.card K + 1 + if B=0 then Fintype.card K else 1

theorem all_degree7 (A B : K) (h : A ≠ 0 ∨ B ≠ 0) :
    zeros7 A B = 2 * Fintype.card K + 1 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  by_cases hb : B = 0
  · have ha := h.resolve_right (not_not_intro hb)
    simp [zeros7, rootsIn, hb, ha]
    omega
  · have he : rootsIn univ (fun s : K => A+B*s) = 1 := by
      apply Nat.le_antisymm (roots_one univ A B h)
      apply Finset.card_pos.mpr
      refine ⟨-A / B, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      change A + B*(-A/B) = 0
      rw [mul_comm B, div_mul_cancel₀ _ hb,add_neg_cancel]
    unfold zeros7
    rw [he, ite_eq_right hb]
    omega

theorem degree7 (K : Type*) [Field K] [Fintype K] :
    (∀ A B : K, (A ≠ 0 ∨ B ≠ 0) → zeros7 A B = 2 * Fintype.card K + 1) ∧
    zeros7 (1 : K) 0 = 2 * Fintype.card K + 1 :=
  ⟨all_degree7, all_degree7 1 0 (.inl one_ne_zero)⟩

end Weighted235.Low
end

#print axioms Weighted235.Low.degree7
#print axioms Weighted235.Low.degree10
#print axioms Weighted235.Low.degree12

