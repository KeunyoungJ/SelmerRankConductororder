import SelmerRank.PfaffianForbiddenData

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Module
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F] [Infinite F]

theorem pfaffian_forbidden_4 (A : AlternatingFive F) (h : PfaffianFiniteHyperplaneIntersections A)
    (hp : PfaffianForbiddenPattern A 3) : False := by
  let L : Fin 3 → PfaffianCoordinates F →ₗ[F] F := ![LinearMap.proj 2,LinearMap.proj 3,LinearMap.proj 4]
  let U := LinearMap.ker (LinearMap.pi L)
  have hU : 2≤finrank F U := pfaffianLinearKernel_finrank 3 L
  apply pfaffian_no_line A h U hU (LinearMap.proj 2) (pfaffianCoordProjection_ne_zero 2)
  · intro t ht
    exact (pfaffianLinearKernel_iff 3 L t).mp ht 0
  · intro t ht
    have ht' := (pfaffianLinearKernel_iff 3 L t).mp ht
    have h01 : pfaffianEvaluation A t 0 1=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 0 (by decide))
      · exact Or.inr (hp 10 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h02 : pfaffianEvaluation A t 0 2=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 1 (by decide))
      · exact Or.inr (hp 11 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h03 : pfaffianEvaluation A t 0 3=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 2 (by decide))
      · exact Or.inr (hp 12 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h04 : pfaffianEvaluation A t 0 4=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 3 (by decide))
      · exact Or.inr (hp 13 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h12 : pfaffianEvaluation A t 1 2=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 4 (by decide))
      · exact Or.inr (hp 14 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h13 : pfaffianEvaluation A t 1 3=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 5 (by decide))
      · exact Or.inr (hp 15 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h14 : pfaffianEvaluation A t 1 4=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 6 (by decide))
      · exact Or.inr (hp 16 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    exact pfaffianCurvePoint_of_twoRows A t h01 h02 h03 h04 h12 h13 h14

theorem pfaffian_forbidden_5 (A : AlternatingFive F) (h : PfaffianFiniteHyperplaneIntersections A)
    (hp : PfaffianForbiddenPattern A 4) : False := by
  let L : Fin 3 → PfaffianCoordinates F →ₗ[F] F := ![LinearMap.proj 2,LinearMap.proj 3,LinearMap.proj 4]
  let U := LinearMap.ker (LinearMap.pi L)
  have hU : 2≤finrank F U := pfaffianLinearKernel_finrank 3 L
  apply pfaffian_no_line A h U hU (LinearMap.proj 2) (pfaffianCoordProjection_ne_zero 2)
  · intro t ht
    exact (pfaffianLinearKernel_iff 3 L t).mp ht 0
  · intro t ht
    have ht' := (pfaffianLinearKernel_iff 3 L t).mp ht
    have h01 : pfaffianEvaluation A t 0 1=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 0 (by decide))
      · exact Or.inr (hp 10 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h02 : pfaffianEvaluation A t 0 2=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 1 (by decide))
      · exact Or.inr (hp 11 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h03 : pfaffianEvaluation A t 0 3=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 2 (by decide))
      · exact Or.inr (hp 12 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h12 : pfaffianEvaluation A t 1 2=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 4 (by decide))
      · exact Or.inr (hp 14 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h13 : pfaffianEvaluation A t 1 3=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 5 (by decide))
      · exact Or.inr (hp 15 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    have h23 : pfaffianEvaluation A t 2 3=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 7 (by decide))
      · exact Or.inr (hp 17 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
      · exact Or.inl (ht' 2)
    exact pfaffianCurvePoint_of_topFourZero A t h01 h02 h03 h12 h13 h23

theorem pfaffian_forbidden_6 (A : AlternatingFive F) (h : PfaffianFiniteHyperplaneIntersections A)
    (hp : PfaffianForbiddenPattern A 5) : False := by
  let L : Fin 3 → PfaffianCoordinates F →ₗ[F] F := ![LinearMap.proj 3,LinearMap.proj 4,pfaffianEntryLinear A 2 3]
  let U := LinearMap.ker (LinearMap.pi L)
  have hU : 2≤finrank F U := pfaffianLinearKernel_finrank 3 L
  apply pfaffian_no_line A h U hU (LinearMap.proj 3) (pfaffianCoordProjection_ne_zero 3)
  · intro t ht
    exact (pfaffianLinearKernel_iff 3 L t).mp ht 0
  · intro t ht
    have ht' := (pfaffianLinearKernel_iff 3 L t).mp ht
    have h01 : pfaffianEvaluation A t 0 1=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 0 (by decide))
      · exact Or.inr (hp 10 (by decide))
      · exact Or.inr (hp 20 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
    have h02 : pfaffianEvaluation A t 0 2=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 1 (by decide))
      · exact Or.inr (hp 11 (by decide))
      · exact Or.inr (hp 21 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
    have h03 : pfaffianEvaluation A t 0 3=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 2 (by decide))
      · exact Or.inr (hp 12 (by decide))
      · exact Or.inr (hp 22 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
    have h12 : pfaffianEvaluation A t 1 2=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 4 (by decide))
      · exact Or.inr (hp 14 (by decide))
      · exact Or.inr (hp 24 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
    have h13 : pfaffianEvaluation A t 1 3=0 := by
      apply pfaffianEntry_zero_of_support
      intro a
      fin_cases a
      · exact Or.inr (hp 5 (by decide))
      · exact Or.inr (hp 15 (by decide))
      · exact Or.inr (hp 25 (by decide))
      · exact Or.inl (ht' 0)
      · exact Or.inl (ht' 1)
    have h23 : pfaffianEvaluation A t 2 3=0 :=
      (pfaffianEntryLinear_apply A 2 3 t).symm.trans (ht' 2)
    exact pfaffianCurvePoint_of_topFourZero A t h01 h02 h03 h12 h13 h23

end SelmerRank
