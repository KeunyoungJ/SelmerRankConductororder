import SelmerRank.PfaffianHyperplane
import SelmerRank.ProjectiveSubspaceZero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

set_option autoImplicit false
noncomputable section
open Matrix Module
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

abbrev PfaffianCoordinates (F : Type) := Fin 5 → F

def pfaffianEntryLinear (A : AlternatingFive F) (i j : Fin 5) :
    PfaffianCoordinates F →ₗ[F] F :=
  ∑ a, A.val a i j • LinearMap.proj a

theorem pfaffianEntryLinear_apply (A : AlternatingFive F) (i j : Fin 5) (t : PfaffianCoordinates F) :
    pfaffianEntryLinear A i j t=pfaffianEvaluation A t i j := by
  simp [pfaffianEntryLinear,pfaffianEvaluation,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

def pfaffianQuadratic (A : AlternatingFive F) (i j k l : Fin 5) : QuadraticForm F (PfaffianCoordinates F) :=
  QuadraticMap.linMulLin (pfaffianEntryLinear A i j) (pfaffianEntryLinear A k l) -
  QuadraticMap.linMulLin (pfaffianEntryLinear A i k) (pfaffianEntryLinear A j l) +
  QuadraticMap.linMulLin (pfaffianEntryLinear A i l) (pfaffianEntryLinear A j k)

theorem pfaffianQuadratic_apply (A : AlternatingFive F) (i j k l : Fin 5) (t : PfaffianCoordinates F) :
    pfaffianQuadratic A i j k l t=pfaffianFour (pfaffianEvaluation A t) i j k l := by
  simp [pfaffianQuadratic,pfaffianFour,pfaffianEntryLinear_apply,QuadraticMap.linMulLin_apply]

/-- A nondegenerate integral projective curve has finite intersection
with each hyperplane. We retain the projective points of the actual
five Pfaffian equations in this geometric condition. -/
def PfaffianFiniteHyperplaneIntersections (A : AlternatingFive F) : Prop :=
  ∀ l : PfaffianCoordinates F →ₗ[F] F, l≠0 →
    (projectiveImage (F:=F) {t | pfaffianCurvePoint A t ∧ l t=0}).Finite

theorem pfaffianCoordProjection_ne_zero (i : Fin 5) :
    (LinearMap.proj i : PfaffianCoordinates F →ₗ[F] F)≠0 := by
  intro h
  have hh := LinearMap.congr_fun h (Pi.single i 1)
  simp at hh

theorem pfaffianLinearKernel_finrank (n : ℕ) (l : Fin n → PfaffianCoordinates F →ₗ[F] F) :
    5-n≤finrank F (LinearMap.ker (LinearMap.pi l)) := by
  have h := (LinearMap.pi l).finrank_range_add_finrank_ker
  have h' := Submodule.finrank_le (LinearMap.range (LinearMap.pi l))
  have hV : finrank F (PfaffianCoordinates F)=5 := by simp [PfaffianCoordinates]
  have hW : finrank F (Fin n→F)=n := by simp
  rw [hV] at h
  rw [hW] at h'
  omega

theorem pfaffianLinearKernel_iff (n : ℕ) (l : Fin n → PfaffianCoordinates F →ₗ[F] F)
    (x : PfaffianCoordinates F) :
    x∈LinearMap.ker (LinearMap.pi l) ↔ ∀ i, l i x=0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h i=>congrFun h i,fun h=>funext h⟩

variable [Infinite F]

theorem pfaffian_no_line (A : AlternatingFive F) (h : PfaffianFiniteHyperplaneIntersections A)
    (U : Submodule F (PfaffianCoordinates F)) (hU : 2≤finrank F U)
    (l : PfaffianCoordinates F →ₗ[F] F) (hl : l≠0)
    (hUl : ∀ t∈U, l t=0) (hcurve : ∀ t∈U, pfaffianCurvePoint A t) : False := by
  exact (projectiveSubspace_infinite U hU) ((h l hl).subset
    (projectiveImage_mono (fun t ht=>⟨hcurve t ht,hUl t ht⟩)))

theorem pfaffian_no_planeQuadric [IsAlgClosed F] (A : AlternatingFive F)
    (h : PfaffianFiniteHyperplaneIntersections A)
    (U : Submodule F (PfaffianCoordinates F)) (hU : 3≤finrank F U)
    (l : PfaffianCoordinates F →ₗ[F] F) (hl : l≠0)
    (Q : QuadraticForm F (PfaffianCoordinates F))
    (hUl : ∀ t∈U, l t=0) (hcurve : ∀ t∈U, Q t=0 → pfaffianCurvePoint A t) : False := by
  exact (projectiveSubspace_quadratic_infinite U hU Q) ((h l hl).subset
    (projectiveImage_mono (fun t ht=>⟨hcurve t ht.1 ht.2,hUl t ht.1⟩)))

end SelmerRank
