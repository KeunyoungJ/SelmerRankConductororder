import SelmerRank.PfaffianForbiddenData

set_option autoImplicit false
noncomputable section
open Matrix Module
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

def pfaffianQuadratics (A : AlternatingFive F) : Fin 5 → QuadraticForm F (PfaffianCoordinates F) :=
  ![pfaffianQuadratic A 0 1 2 3,pfaffianQuadratic A 0 1 2 4,
    pfaffianQuadratic A 0 1 3 4,pfaffianQuadratic A 0 2 3 4,pfaffianQuadratic A 1 2 3 4]

def pfaffianDifferential (A : AlternatingFive F) (t : PfaffianCoordinates F) :
    PfaffianCoordinates F →ₗ[F] PfaffianCoordinates F :=
  LinearMap.pi (fun i=>(pfaffianQuadratics A i).polarBilin t)

def pfaffianFourDifferential (M N : Matrix (Fin 5) (Fin 5) F) (i j k l : Fin 5) : F :=
  M i j*N k l+N i j*M k l-M i k*N j l-N i k*M j l+M i l*N j k+N i l*M j k

theorem pfaffianEvaluation_add (A : AlternatingFive F) (t s : PfaffianCoordinates F) (i j : Fin 5) :
    pfaffianEvaluation A (t+s) i j=pfaffianEvaluation A t i j+pfaffianEvaluation A s i j := by
  simp only [← pfaffianEntryLinear_apply,map_add]

theorem pfaffianQuadratic_polar (A : AlternatingFive F) (t s : PfaffianCoordinates F) (i j k l : Fin 5) :
    (pfaffianQuadratic A i j k l).polarBilin t s =
      pfaffianFourDifferential (pfaffianEvaluation A t) (pfaffianEvaluation A s) i j k l := by
  rw [QuadraticMap.polarBilin_apply_apply]
  unfold QuadraticMap.polar
  simp only [pfaffianQuadratic_apply,pfaffianFour,pfaffianFourDifferential,pfaffianEvaluation_add]
  ring

theorem pfaffianDifferential_apply (A : AlternatingFive F) (t s : PfaffianCoordinates F) :
    pfaffianDifferential A t s=
      ![pfaffianFourDifferential (pfaffianEvaluation A t) (pfaffianEvaluation A s) 0 1 2 3,
        pfaffianFourDifferential (pfaffianEvaluation A t) (pfaffianEvaluation A s) 0 1 2 4,
        pfaffianFourDifferential (pfaffianEvaluation A t) (pfaffianEvaluation A s) 0 1 3 4,
        pfaffianFourDifferential (pfaffianEvaluation A t) (pfaffianEvaluation A s) 0 2 3 4,
        pfaffianFourDifferential (pfaffianEvaluation A t) (pfaffianEvaluation A s) 1 2 3 4] := by
  funext i
  change (pfaffianQuadratics A i).polarBilin t s=_
  fin_cases i <;> exact pfaffianQuadratic_polar A t s _ _ _ _

/-- The affine cone over a smooth degree-five genus-one curve has
tangent dimension two at every nonzero point. Equivalently the actual
five-equation differential has rank at least three. -/
def PfaffianTangentRegular (A : AlternatingFive F) : Prop :=
  ∀ t : PfaffianCoordinates F, t≠0 → pfaffianCurvePoint A t →
    3≤finrank F (LinearMap.range (pfaffianDifferential A t))

theorem pfaffian_differential_two_conditions_singular (A : AlternatingFive F)
    (h : PfaffianTangentRegular A) (t : PfaffianCoordinates F) (ht : t≠0)
    (hp : pfaffianCurvePoint A t)
    (l m : PfaffianCoordinates F →ₗ[F] F)
    (hz : ∀ s, l s=0 → m s=0 → pfaffianDifferential A t s=0) : False := by
  let L : Fin 2 → PfaffianCoordinates F →ₗ[F] F := ![l,m]
  let U := LinearMap.ker (LinearMap.pi L)
  have hU : 3≤finrank F U := pfaffianLinearKernel_finrank 2 L
  have hle : U≤LinearMap.ker (pfaffianDifferential A t) := by
    intro s hs
    have hh := (pfaffianLinearKernel_iff 2 L s).mp hs
    exact LinearMap.mem_ker.mpr (hz s (hh 0) (hh 1))
  have h₁ := hU.trans (Submodule.finrank_mono hle)
  have h₂ := h t ht hp
  have h₃ := (pfaffianDifferential A t).finrank_range_add_finrank_ker
  have hV : finrank F (PfaffianCoordinates F)=5 := by simp [PfaffianCoordinates]
  rw [hV] at h₃
  omega

theorem pfaffianEvaluation_single (A : AlternatingFive F) (i : Fin 5) :
    pfaffianEvaluation A (Pi.single i 1)=A.val i := by
  unfold pfaffianEvaluation
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem pfaffianSingle_ne_zero (i : Fin 5) :
    (Pi.single i 1 : PfaffianCoordinates F)≠0 := by
  intro h
  have hh := congrFun h i
  simp at hh

end SelmerRank
