import SelmerRank.LastPfaffianEntryFormulas
import SelmerRank.PfaffianQuadraticFactor
import SelmerRank.PfaffianForbiddenRow

set_option autoImplicit false
noncomputable section
open Matrix Module
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F] [Infinite F]

theorem lastPfaffianProduct_d_ne_zero (A : AlternatingFive F) (h : LastPfaffianPattern A)
    (hf : PfaffianFiniteHyperplaneIntersections A) (hi : PfaffianInfiniteCurve A) :
    A.val 3 0 3*A.val 3 1 2≠0 := by
  intro hz
  let L : PfaffianCoordinates F →ₗ[F] F :=
    A.val 4 0 1 • pfaffianEntryLinear A 2 3 - A.val 4 0 2 • pfaffianEntryLinear A 1 3 +
    (A.val 3 0 3*A.val 4 1 2 + A.val 4 0 3*A.val 3 1 2) • LinearMap.proj 3 +
    (A.val 4 0 3*A.val 4 1 2) • LinearMap.proj 4
  apply pfaffian_firstQuadratic_not_factor A hf hi (LinearMap.proj 4) L (pfaffianCoordProjection_ne_zero 4)
  intro t
  rw [pfaffianQuadratic_apply,pfaffianFour,lastPfaffianEntry01 A h,lastPfaffianEntry02 A h,
    lastPfaffianEntry03 A h,lastPfaffianEntry12 A h]
  simp [L,pfaffianEntryLinear_apply,smul_eq_mul]
  linear_combination t 3^2*hz

theorem lastPfaffianProduct_c_ne_zero [IsAlgClosed F] (A : AlternatingFive F) (h : LastPfaffianPattern A)
    (hf : PfaffianFiniteHyperplaneIntersections A) :
    A.val 2 0 4*A.val 2 1 3≠0 := by
  intro hz
  rcases mul_eq_zero.mp hz with h04|h13
  · apply pfaffian_row0_two_conditions_impossible A hf (LinearMap.proj 3) (LinearMap.proj 4)
    intro t ht3 ht4 j hj
    change t 3=0 at ht3
    change t 4=0 at ht4
    fin_cases j
    · exact (hj rfl).elim
    · change pfaffianEvaluation A t 0 1=0
      rw [lastPfaffianEntry01 A h,ht4,zero_mul]
    · change pfaffianEvaluation A t 0 2=0
      rw [lastPfaffianEntry02 A h,ht4,zero_mul]
    · simp [lastPfaffianEntry03 A h,ht3,ht4]
    · simp [lastPfaffianEntry04 A h,ht3,ht4,h04]
  · let L : Fin 3 → PfaffianCoordinates F →ₗ[F] F :=
      ![LinearMap.proj 3,LinearMap.proj 4,pfaffianEntryLinear A 2 3]
    let U := LinearMap.ker (LinearMap.pi L)
    have hU : 2≤finrank F U := pfaffianLinearKernel_finrank 3 L
    apply pfaffian_no_line A hf U hU (LinearMap.proj 3) (pfaffianCoordProjection_ne_zero 3)
    · intro t ht
      exact (pfaffianLinearKernel_iff 3 L t).mp ht 0
    · intro t ht
      have hh := (pfaffianLinearKernel_iff 3 L t).mp ht
      have ht3 : t 3=0 := hh 0
      have ht4 : t 4=0 := hh 1
      apply pfaffianCurvePoint_of_topFourZero A t
      · simp [lastPfaffianEntry01 A h,ht4]
      · simp [lastPfaffianEntry02 A h,ht4]
      · simp [lastPfaffianEntry03 A h,ht3,ht4]
      · simp [lastPfaffianEntry12 A h,ht3,ht4]
      · simp [lastPfaffianEntry13 A h,ht3,ht4,h13]
      · exact (pfaffianEntryLinear_apply A 2 3 t).symm.trans (hh 2)

theorem lastPfaffianProduct_b_ne_zero (A : AlternatingFive F) (h : LastPfaffianPattern A)
    (hf : PfaffianFiniteHyperplaneIntersections A) :
    A.val 1 1 4*A.val 1 2 3≠0 := by
  intro hz
  let L : Fin 3 → PfaffianCoordinates F →ₗ[F] F := ![LinearMap.proj 2,LinearMap.proj 3,LinearMap.proj 4]
  let U := LinearMap.ker (LinearMap.pi L)
  have hU : 2≤finrank F U := pfaffianLinearKernel_finrank 3 L
  apply pfaffian_no_line A hf U hU (LinearMap.proj 2) (pfaffianCoordProjection_ne_zero 2)
  · intro t ht
    exact (pfaffianLinearKernel_iff 3 L t).mp ht 0
  · intro t ht
    have hh := (pfaffianLinearKernel_iff 3 L t).mp ht
    have ht2 : t 2=0 := hh 0
    have ht3 : t 3=0 := hh 1
    have ht4 : t 4=0 := hh 2
    apply pfaffianCurvePoint_of_row0 A t
    · simp [lastPfaffianEntry01 A h,ht4]
    · simp [lastPfaffianEntry02 A h,ht4]
    · simp [lastPfaffianEntry03 A h,ht3,ht4]
    · simp [lastPfaffianEntry04 A h,ht2,ht3,ht4]
    · rw [pfaffianQuadratic_apply,pfaffianFour]
      simp only [lastPfaffianEntry12 A h,lastPfaffianEntry13 A h,
        lastPfaffianEntry14 A h,lastPfaffianEntry23 A h,ht2,ht3,ht4,zero_mul,add_zero,zero_add,sub_zero]
      linear_combination t 1^2*hz

theorem lastPfaffianPattern_hyperplane_of_geometry [IsAlgClosed F] (A : AlternatingFive F)
    (h : LastPfaffianPattern A) (hf : PfaffianFiniteHyperplaneIntersections A)
    (hi : PfaffianInfiniteCurve A) (t : PfaffianCoordinates F)
    (ht : pfaffianCurvePoint A t) (h4 : t 4=0) : t 3=0 ∧ t 2=0 ∧ t 1=0 :=
  lastPfaffianPattern_hyperplane A h
    (lastPfaffianProduct_d_ne_zero A h hf hi)
    (lastPfaffianProduct_c_ne_zero A h hf)
    (lastPfaffianProduct_b_ne_zero A h hf) t ht h4

end SelmerRank
