import Std

/-!
A second exact verifier for Section 4 of AllDegrees.md. All data are
constructed here. In contrast to reduction.py, enumerate the actual four
nonnegative exponents, with no test for membership in the residual semigroup.
The finite theorem uses native_decide. The proofs about forms and their
boundary restrictions are in AllDegrees.md and Boundary.md.
-/

namespace Plane235.Reduction

structure Case where
  a : Nat
  b : Nat
  width : Nat
  j : Nat
  deriving DecidableEq, Repr

def Case.degree (c : Case) : Nat := 2*c.a + 3*c.b + 6*c.width

def casesList : List Case :=
  ([(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)] : List (Nat × Nat)).flatMap fun (a,b) =>
  (List.range 12).flatMap fun l =>
  let d := 2*a+3*b+6*l
  (List.range (d/5+1)).filterMap fun j =>
    if d > 0 ∧ d-5*j ≠ 1 then some ⟨a,b,l,j⟩ else none

structure Product where
  u : Nat
  v : Nat
  k : Nat
  l : Nat

def products (d : Nat) : List Product :=
  (List.range (d/5+1)).flatMap fun k =>
  (List.range ((d-5*k)/6+1)).flatMap fun l =>
  (List.range ((d-5*k-6*l)/3+1)).filterMap fun v =>
    let u := (d-5*k-6*l-3*v)/2
    if 2*u+3*v+5*k+6*l = d ∧ (k = 0 ∨ 0 < u ∧ 0 < v) then
      some ⟨u,v,k,l⟩
    else none

def Product.cost (p : Product) (q : Nat) : Nat :=
  (q-p.k)*(q-1-p.l) + (if p.u = 0 then q else 0) + (if p.v = 0 then q else 0)

def Product.fits (p : Product) (q : Nat) : Bool := decide (p.k ≤ q ∧ p.l < q)

def lower (c : Case) (q : Nat) (second : Bool) : Nat :=
  let j := c.j
  let r := c.degree-5*j
  -- Independently count solutions of 2p+3m=r.
  let h := ((List.range (r/3+1)).filter fun m => (r-3*m)%2 == 0).length - 1
  let cy := if c.b = 0 then max 1 (q-min c.width (j/2))
            else if j > 0 ∧ r ∈ [0,2,4] then q-1-j/2 else 0
  let cx := if c.a = 0 then max 1 (q-min c.width (j/3))
            else if j > 0 ∧ r ∈ [0,3] then q-1-j/3 else 0
  let vertex := if r = 0 ∧ j > 0 then 1 else 0
  cy + cx + vertex + if second then (q-j)*(q-1-h) else q*(q-1-c.width)

def fields : List Nat := [2,3,4,5,7,8,9,11,13]

-- (q, case (a,b,L,j), required support), in the order of Boundary.md.
def exceptions : List (Nat × Case × Nat) :=
  [(4,⟨2,0,3,4⟩,3), (4,⟨3,0,3,4⟩,3), (7,⟨1,0,5,6⟩,12),
   (7,⟨2,0,5,6⟩,12), (8,⟨1,0,7,8⟩,7), (8,⟨2,0,7,8⟩,6),
   (9,⟨1,0,7,8⟩,16), (9,⟨0,1,8,9⟩,7), (11,⟨1,0,9,10⟩,18)]

def small (c : Case) (ps : List Product) (q : Nat) : Bool :=
  let allowed := ps.filter (·.fits q)
  let support := max (lower c q false) (lower c q true)
  allowed.any (fun p => decide (p.cost q ≤ support)) ||
    exceptions.any (fun (Q,x,d) => decide (Q = q ∧ x = c) &&
      allowed.any (fun p => p.cost q == d) &&
      allowed.all (fun p => decide (p.cost q ≥ d)))

def large (c : Case) (ps : List Product) : Bool :=
  [false,true].any fun i =>
    let x := lower c 16 i
    let y := lower c 17 i
    ps.any fun p => p.fits 16 && decide
      (p.cost 16 ≤ x ∧ x + p.cost 17 ≤ y + p.cost 16)

def verified : Bool :=
  casesList.length == 553 &&
    casesList.all fun c =>
      let ps := products c.degree
      large c ps && fields.all (small c ps)

theorem finite_reduction : verified = true := by native_decide

-- Monotonicity of a nonnegative affine difference at and above the cut.
theorem affine_extension (x y m n : Nat) (hx : m ≤ x)
    (hxy : x + n ≤ y + m) (t : Nat) :
    m + t*n + t*x ≤ x + t*y + t*m := by
  have h := Nat.mul_le_mul_left t hxy
  simp only [Nat.mul_add] at h
  omega

#print axioms finite_reduction
#print axioms affine_extension

end Plane235.Reduction
