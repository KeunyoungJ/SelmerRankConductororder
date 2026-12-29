import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def projectiveImage (S : Set V) : Set (Projectivization F V) :=
  {p | ∃ (v : V) (hv : v≠0), v∈S ∧ Projectivization.mk F v hv=p}

theorem projectiveImage_mono {S T : Set V} (h : S⊆T) :
    projectiveImage (F:=F) S⊆projectiveImage T := by
  rintro p ⟨v,hv,hs,rfl⟩
  exact ⟨v,hv,h hs,rfl⟩

/-- A quadratic form on a projective line over an algebraically closed
field has a zero. -/
theorem quadraticForm_line_has_zero [IsAlgClosed F] (Q : QuadraticForm F V)
    (u w : V) :
    (Q w=0) ∨ ∃ t : F, Q (u+t•w)=0 := by
  by_cases h : Q w=0
  · exact Or.inl h
  · obtain ⟨B,hB⟩ := Q.exists_companion
    let P : F[X] := C (Q w)*X^2+C (B u w)*X+C (Q u)
    have hp : P.coeff 2=Q w := by
      simp [P,coeff_add,coeff_C_mul,coeff_X_pow]
    have hd : P.degree≠0 := by
      have h' : 2≤P.natDegree := le_natDegree_of_ne_zero (hp ▸ h)
      exact fun he=>by rw [natDegree,he] at h'; simp at h'
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P hd
    apply Or.inr
    refine ⟨t,?_⟩
    rw [hB,Q.map_smul,map_smul]
    change Q u+(t*t)*Q w+t*B u w=0
    have ht' : P.eval t=0 := ht
    simp [P] at ht'
    linear_combination ht'

/-- Polynomial normal to a line in the projective plane. -/
def planePointPolynomial (x : Fin 3 → F) : F[X] :=
  C (x 0)+C (x 1)*X+C (x 2)*X^2

theorem planePointPolynomial_ne_zero (x : Fin 3 → F) (hx : x≠0) :
    planePointPolynomial x≠0 := by
  intro he
  apply hx
  funext i
  fin_cases i
  · have h := congrArg (fun P : F[X]=>P.coeff 0) he
    simpa [planePointPolynomial,coeff_add,coeff_C_mul,coeff_X_pow] using h
  · have h := congrArg (fun P : F[X]=>P.coeff 1) he
    simpa [planePointPolynomial,coeff_add,coeff_C_mul,coeff_X_pow] using h
  · have h := congrArg (fun P : F[X]=>P.coeff 2) he
    simpa [planePointPolynomial,coeff_add,coeff_C_mul,coeff_X_pow] using h

theorem planePointPolynomial_eval (x : Fin 3 → F) (t : F) :
    (planePointPolynomial x).eval t=x 0+x 1*t+x 2*t^2 := by
  simp [planePointPolynomial]

theorem planePointPolynomial_eval_smul (a t : F) (x : Fin 3 → F) :
    (planePointPolynomial (a•x)).eval t=a*(planePointPolynomial x).eval t := by
  rw [planePointPolynomial_eval,planePointPolynomial_eval]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Every finite set of points of the projective plane can be avoided
by a line with normal coordinates (1,t,t²). -/
theorem projectivePlane_finite_avoid (S : Set (Projectivization F (Fin 3 → F)))
    [Infinite F] (hS : S.Finite) :
    ∃ t : F, ∀ p∈S, (planePointPolynomial p.rep).eval t≠0 := by
  let U := hS.toFinset.biUnion (fun p=>(planePointPolynomial p.rep).roots.toFinset)
  obtain ⟨t,ht⟩ := U.exists_notMem
  refine ⟨t,fun p hp he=>ht ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨p,(Set.Finite.mem_toFinset hS).mpr hp,?_⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots (planePointPolynomial_ne_zero _ p.rep_nonzero)]
  exact he

theorem projectivePlane_quadratic_infinite [IsAlgClosed F] [Infinite F]
    (Q : QuadraticForm F (Fin 3 → F)) :
    (projectiveImage (F:=F) {x | Q x=0}).Infinite := by
  intro hfin
  obtain ⟨t,ht⟩ := projectivePlane_finite_avoid _ hfin
  let u : Fin 3 → F := ![-t,1,0]
  let w : Fin 3 → F := ![-t^2,0,1]
  have hw : w≠0 := fun h=>one_ne_zero (congrFun h 2)
  have hu (a : F) : u+a•w≠0 := by
    intro h
    have he := congrFun h 1
    change 1+a*0=0 at he
    simp at he
  have hwu : (planePointPolynomial w).eval t=0 := by rw [planePointPolynomial_eval]; simp [w]
  have huu (a : F) : (planePointPolynomial (u+a•w)).eval t=0 := by
    rw [planePointPolynomial_eval]
    simp [u,w,Pi.add_apply,smul_eq_mul]
  obtain ⟨x,hx,hQ,hP⟩ : ∃ (x : Fin 3 → F), x≠0 ∧ Q x=0 ∧ (planePointPolynomial x).eval t=0 := by
    rcases quadraticForm_line_has_zero Q u w with h|⟨a,ha⟩
    · exact ⟨w,hw,h,hwu⟩
    · exact ⟨u+a•w,hu a,ha,huu a⟩
  let p := Projectivization.mk F x hx
  have hp : p∈projectiveImage (F:=F) {x | Q x=0} := ⟨x,hx,hQ,rfl⟩
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F p.rep x p.rep_nonzero hx).mp p.mk_rep
  apply ht p hp
  rw [← ha,planePointPolynomial_eval_smul,hP,mul_zero]

end SelmerRank
