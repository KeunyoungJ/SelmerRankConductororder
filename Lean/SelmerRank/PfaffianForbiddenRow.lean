import SelmerRank.PfaffianForbiddenData

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Module
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F] [Infinite F] [IsAlgClosed F]

/-- If two linear conditions suffice to make the first row zero,
the remaining Pfaffian cuts a projective conic in a subspace of
vector dimension at least three. -/
theorem pfaffian_row0_two_conditions_impossible (A : AlternatingFive F)
    (h : PfaffianFiniteHyperplaneIntersections A)
    (l m : PfaffianCoordinates F →ₗ[F] F)
    (hrow : ∀ t, l t=0 → m t=0 →
      ∀ j : Fin 5, j≠0 → pfaffianEvaluation A t 0 j=0) : False := by
  let l' := if l=0 then (LinearMap.proj (0:Fin 5) : PfaffianCoordinates F →ₗ[F] F) else l
  have hl' : l'≠0 := by
    dsimp [l']
    split
    · exact pfaffianCoordProjection_ne_zero 0
    · assumption
  let L : Fin 2 → PfaffianCoordinates F →ₗ[F] F := ![l',m]
  let U := LinearMap.ker (LinearMap.pi L)
  have hU : 3≤finrank F U := pfaffianLinearKernel_finrank 2 L
  apply pfaffian_no_planeQuadric A h U hU l' hl' (pfaffianQuadratic A 1 2 3 4)
  · intro t ht
    exact (pfaffianLinearKernel_iff 2 L t).mp ht 0
  · intro t ht hQ
    have ht' := (pfaffianLinearKernel_iff 2 L t).mp ht
    have hl : l t=0 := by
      by_cases he : l=0
      · rw [he,LinearMap.zero_apply]
      · have hh := ht' 0
        simpa [L,l',he] using hh
    have hm : m t=0 := ht' 1
    refine pfaffianCurvePoint_of_row0 A t
      (hrow t hl hm 1 (by decide)) (hrow t hl hm 2 (by decide))
      (hrow t hl hm 3 (by decide)) (hrow t hl hm 4 (by decide)) hQ

/-- First forbidden pattern: the two entries 12,13 vanish identically. -/
theorem pfaffian_forbidden_1 (A : AlternatingFive F) (h : PfaffianFiniteHyperplaneIntersections A)
    (hp : PfaffianForbiddenPattern A 0) : False := by
  apply pfaffian_row0_two_conditions_impossible A h (pfaffianEntryLinear A 0 3) (pfaffianEntryLinear A 0 4)
  intro t h3 h4 j hj
  fin_cases j
  · exact (hj rfl).elim
  · apply pfaffianEntry_zero_of_support
    intro a
    apply Or.inr
    fin_cases a
    · exact hp 0 (by decide)
    · exact hp 10 (by decide)
    · exact hp 20 (by decide)
    · exact hp 30 (by decide)
    · exact hp 40 (by decide)
  · apply pfaffianEntry_zero_of_support
    intro a
    apply Or.inr
    fin_cases a
    · exact hp 1 (by decide)
    · exact hp 11 (by decide)
    · exact hp 21 (by decide)
    · exact hp 31 (by decide)
    · exact hp 41 (by decide)
  · exact (pfaffianEntryLinear_apply A 0 3 t).symm.trans h3
  · exact (pfaffianEntryLinear_apply A 0 4 t).symm.trans h4

/-- Second forbidden pattern: on t5=0 the first three entries of
the first row vanish, and one further linear condition kills the row. -/
theorem pfaffian_forbidden_2 (A : AlternatingFive F) (h : PfaffianFiniteHyperplaneIntersections A)
    (hp : PfaffianForbiddenPattern A 1) : False := by
  apply pfaffian_row0_two_conditions_impossible A h (LinearMap.proj 4) (pfaffianEntryLinear A 0 4)
  intro t ht h4 j hj
  fin_cases j
  · exact (hj rfl).elim
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 0 (by decide))
    · exact Or.inr (hp 10 (by decide))
    · exact Or.inr (hp 20 (by decide))
    · exact Or.inr (hp 30 (by decide))
    · exact Or.inl ht
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 1 (by decide))
    · exact Or.inr (hp 11 (by decide))
    · exact Or.inr (hp 21 (by decide))
    · exact Or.inr (hp 31 (by decide))
    · exact Or.inl ht
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 2 (by decide))
    · exact Or.inr (hp 12 (by decide))
    · exact Or.inr (hp 22 (by decide))
    · exact Or.inr (hp 32 (by decide))
    · exact Or.inl ht
  · exact (pfaffianEntryLinear_apply A 0 4 t).symm.trans h4

/-- Eighth forbidden pattern: on the plane t4=t5=0 the first row
vanishes identically. -/
theorem pfaffian_forbidden_8 (A : AlternatingFive F) (h : PfaffianFiniteHyperplaneIntersections A)
    (hp : PfaffianForbiddenPattern A 7) : False := by
  apply pfaffian_row0_two_conditions_impossible A h (LinearMap.proj 3) (LinearMap.proj 4)
  intro t ht ht' j hj
  fin_cases j
  · exact (hj rfl).elim
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 0 (by decide))
    · exact Or.inr (hp 10 (by decide))
    · exact Or.inr (hp 20 (by decide))
    · exact Or.inl ht
    · exact Or.inl ht'
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 1 (by decide))
    · exact Or.inr (hp 11 (by decide))
    · exact Or.inr (hp 21 (by decide))
    · exact Or.inl ht
    · exact Or.inl ht'
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 2 (by decide))
    · exact Or.inr (hp 12 (by decide))
    · exact Or.inr (hp 22 (by decide))
    · exact Or.inl ht
    · exact Or.inl ht'
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 3 (by decide))
    · exact Or.inr (hp 13 (by decide))
    · exact Or.inr (hp 23 (by decide))
    · exact Or.inl ht
    · exact Or.inl ht'

end SelmerRank
