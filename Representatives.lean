module

public import Extremal
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
open scoped Classical
open Finset

/-!
The three point counts are evaluations of explicit polynomials on triples.
Here (s,t) with t ≠ 0 gives (t,t²,s*t³), another representative of the
normalized triple in LowDegrees.md. The classification of geometric orbits
is proved in the paper. This file does not assume the point-count formulas.
-/
namespace Weighted235.Low

theorem monomials7 (i j k : ℕ) :
    2*i+3*j+5*k = 7 ↔ (i,j,k) = (2,1,0) ∨ (i,j,k) = (1,0,1) := by
  have aux : 2*i+3*j+5*k = 7 → j ≤ 2 ∧ k ≤ 1 := by omega
  constructor
  · intro h
    obtain ⟨hj,hk⟩ := aux h
    interval_cases k <;> interval_cases j <;> simp <;> omega
  · simp only [Prod.mk.injEq]
    omega

theorem monomials10 (i j k : ℕ) :
    2*i+3*j+5*k = 10 ↔ (i,j,k) = (5,0,0) ∨ (i,j,k) = (2,2,0) ∨
    (i,j,k) = (1,1,1) ∨ (i,j,k) = (0,0,2) := by
  have aux : 2*i+3*j+5*k = 10 → j ≤ 3 ∧ k ≤ 2 := by omega
  constructor
  · intro h
    obtain ⟨hj,hk⟩ := aux h
    interval_cases k <;> interval_cases j <;> simp <;> omega
  · simp only [Prod.mk.injEq]
    omega

theorem monomials12 (i j k : ℕ) :
    2*i+3*j+5*k = 12 ↔ (i,j,k) = (6,0,0) ∨ (i,j,k) = (3,2,0) ∨
    (i,j,k) = (0,4,0) ∨ (i,j,k) = (2,1,1) ∨ (i,j,k) = (1,0,2) := by
  have aux : 2*i+3*j+5*k = 12 → j ≤ 4 ∧ k ≤ 2 := by omega
  constructor
  · intro h
    obtain ⟨hj,hk⟩ := aux h
    interval_cases k <;> interval_cases j <;> simp <;> omega
  · simp only [Prod.mk.injEq]
    omega

variable {K : Type*} [Field K] [Fintype K]

def form7 (A B x y z : K) := x * (A*x*y + B*z)
def form10 (A B D E x y z : K) := A*x^5 + B*x^2*y^2 + D*x*y*z + E*z^2
def form12 (A B C D E x y z : K) :=
  A*x^6 + B*x^3*y^2 + C*y^4 + D*x^2*y*z + E*x*z^2

def base (v : K) := if v = 0 then (1 : K) else v

def pointCount (f : K → K → K → K) : ℕ :=
  grid (fun s t => f t (t^2) (s*t^3)) +
  rootsIn univ (fun v => f (base v) 0 (v^3)) +
  rootsIn univ (fun w => f 0 (base w) (w^2)) +
  if f 0 0 1 = 0 then 1 else 0

omit [Fintype K] in
theorem base_ne (v : K) : base v ≠ 0 := by
  by_cases h : v = 0 <;> simp [base,h]

omit [Fintype K] in
theorem roots_congr (U : Finset K) {f g : K → K}
    (h : ∀ x ∈ U, f x = 0 ↔ g x = 0) :
    rootsIn U f = rootsIn U g := congrArg card (filter_congr h)

theorem grid_congr {f g : K → K → K}
    (h : ∀ s t, t ≠ 0 → (f s t = 0 ↔ g s t = 0)) : grid f = grid g := by
  apply sum_congr rfl
  intro s _
  apply roots_congr
  intro t ht
  exact h s t (mem_erase.mp ht).1

theorem scalar_roots (u : K) :
    rootsIn univ (fun x : K => u*x) = if u = 0 then Fintype.card K else 1 := by
  have he : (univ.filter fun x : K => x = 0) = {0} := by ext x; simp
  by_cases h : u = 0 <;> simp [rootsIn,h,he]

theorem pointCount10 (A B D E : K) :
    pointCount (form10 A B D E) = zeros10 A B D E := by
  have hg : grid (fun s t => form10 A B D E t (t^2) (s*t^3)) =
      grid (fun s t => A + t*(B+D*s+E*s^2)) := by
    apply grid_congr
    intro s t ht
    have he : form10 A B D E t (t^2) (s*t^3) = t^5*(A+t*(B+D*s+E*s^2)) := by
      unfold form10
      ring
    rw [he]
    simp [ht]
  have hy : rootsIn univ (fun v => form10 A B D E (base v) 0 (v^3)) =
      rootsIn univ (fun v => A+E*v) := by
    apply roots_congr
    intro v _
    have he : form10 A B D E (base v) 0 (v^3) = (base v)^5 * (A+E*v) := by
      by_cases hv : v = 0
      · simp [form10,hv,base]
      · simp [form10,base,hv]
        ring
    rw [he]
    simp [base_ne]
  have hx : rootsIn univ (fun w => form10 A B D E 0 (base w) (w^2)) =
      rootsIn univ (fun w => E*w) := by
    apply roots_congr
    intro w _
    simp [form10]
  unfold pointCount zeros10 common
  rw [hg,hy,hx,scalar_roots]
  by_cases he : E = 0 <;> simp [form10,he]
  omega

theorem pointCount12 (A B C D E : K) :
    pointCount (form12 A B C D E) = zeros12 A B C D E := by
  have hg : grid (fun s t => form12 A B C D E t (t^2) (s*t^3)) =
      grid (fun s t => A + t*(B+D*s+E*s^2)+C*t^2) := by
    apply grid_congr
    intro s t ht
    have he : form12 A B C D E t (t^2) (s*t^3) = t^6*(A+t*(B+D*s+E*s^2)+C*t^2) := by
      unfold form12
      ring
    rw [he]
    simp [ht]
  have hy : rootsIn univ (fun v => form12 A B C D E (base v) 0 (v^3)) =
      rootsIn univ (fun v => A+E*v) := by
    apply roots_congr
    intro v _
    have he : form12 A B C D E (base v) 0 (v^3) = (base v)^6 * (A+E*v) := by
      by_cases hv : v = 0
      · simp [form12,hv,base]
      · simp [form12,base,hv]
        ring
    rw [he]
    simp [base_ne]
  have hx : rootsIn univ (fun w => form12 A B C D E 0 (base w) (w^2)) =
      if C = 0 then Fintype.card K else 0 := by
    by_cases hc : C = 0 <;> simp [form12,hc,rootsIn,base_ne]
  unfold pointCount zeros12 common
  rw [hg,hy,hx]
  simp [form12]
  omega

theorem pointCount7 (A B : K) : pointCount (form7 A B) = zeros7 A B := by
  have hg : grid (fun s t => form7 A B t (t^2) (s*t^3)) =
      grid (fun s t => t*(A+B*s)) := by
    apply grid_congr
    intro s t ht
    have he : form7 A B t (t^2) (s*t^3) = t^4*(A+B*s) := by
      unfold form7
      ring
    rw [he]
    simp [ht]
  have hy : rootsIn univ (fun v => form7 A B (base v) 0 (v^3)) =
      rootsIn univ (fun v => B*v) := by
    apply roots_congr
    intro v _
    simp [form7,base_ne]
  have hx : rootsIn univ (fun w => form7 A B 0 (base w) (w^2)) = Fintype.card K := by
    simp [form7,rootsIn]
  unfold pointCount zeros7
  rw [hg,hy,hx,grid_mul,scalar_roots]
  simp [form7]
  omega

/-- Sharp bounds stated directly for evaluations on the representative triples. -/
theorem lowDegrees (K : Type*) [Field K] [Fintype K] :
    (∀ A B : K, (A ≠ 0 ∨ B ≠ 0) →
      pointCount (form7 A B) = 2 * Fintype.card K + 1) ∧
    (∀ A B D E : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0) →
      pointCount (form10 A B D E) ≤ 3 * Fintype.card K) ∧
    (∀ A B C D E : K, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0) →
      pointCount (form12 A B C D E) ≤ 3 * Fintype.card K) ∧
    pointCount (form7 (1 : K) 0) = 2 * Fintype.card K + 1 ∧
    pointCount (form10 (0 : K) 0 1 0) = 3 * Fintype.card K ∧
    pointCount (form12 (0 : K) 0 0 1 0) = 3 * Fintype.card K := by
  simp only [pointCount7,pointCount10,pointCount12]
  exact ⟨(degree7 K).1, (degree10 K).1, (degree12 K).1,
    (degree7 K).2, (degree10 K).2, (degree12 K).2⟩

end Weighted235.Low
end

#print axioms Weighted235.Low.monomials7
#print axioms Weighted235.Low.monomials10
#print axioms Weighted235.Low.monomials12
#print axioms Weighted235.Low.pointCount7
#print axioms Weighted235.Low.pointCount10
#print axioms Weighted235.Low.pointCount12
#print axioms Weighted235.Low.lowDegrees

