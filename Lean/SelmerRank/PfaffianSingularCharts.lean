import SelmerRank.PfaffianDifferential

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem pfaffian_singular_two_rows (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (t : PfaffianCoordinates F) (ht : t≠0)
    (h01 : pfaffianEvaluation A t 0 1=0) (h02 : pfaffianEvaluation A t 0 2=0)
    (h03 : pfaffianEvaluation A t 0 3=0) (h04 : pfaffianEvaluation A t 0 4=0)
    (h12 : pfaffianEvaluation A t 1 2=0) (h13 : pfaffianEvaluation A t 1 3=0)
    (h14 : pfaffianEvaluation A t 1 4=0)
    (hglobal : ∀ s, pfaffianEvaluation A s 0 1=0) : False := by
  have hp := pfaffianCurvePoint_of_twoRows A t h01 h02 h03 h04 h12 h13 h14
  apply pfaffian_differential_two_conditions_singular A h t ht hp
    ((LinearMap.proj 3).comp (pfaffianDifferential A t))
    ((LinearMap.proj 4).comp (pfaffianDifferential A t))
  intro s hs hs'
  funext i
  fin_cases i
  · rw [pfaffianDifferential_apply]
    simp [pfaffianFourDifferential,h01,h02,h03,h12,h13,hglobal s]
  · rw [pfaffianDifferential_apply]
    simp [pfaffianFourDifferential,h01,h02,h04,h12,h14,hglobal s]
  · rw [pfaffianDifferential_apply]
    simp [pfaffianFourDifferential,h01,h03,h04,h13,h14,hglobal s]
  · exact hs
  · exact hs'

theorem pfaffian_singular_last_entry (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (t : PfaffianCoordinates F) (ht : t≠0)
    (h01 : pfaffianEvaluation A t 0 1=0) (h02 : pfaffianEvaluation A t 0 2=0)
    (h03 : pfaffianEvaluation A t 0 3=0) (h04 : pfaffianEvaluation A t 0 4=0)
    (h12 : pfaffianEvaluation A t 1 2=0) (h13 : pfaffianEvaluation A t 1 3=0)
    (h14 : pfaffianEvaluation A t 1 4=0)
    (h23 : pfaffianEvaluation A t 2 3=0) (h24 : pfaffianEvaluation A t 2 4=0)
    (l m : PfaffianCoordinates F →ₗ[F] F)
    (hz : ∀ s, l s=0 → m s=0 →
      pfaffianEvaluation A s 0 1=0 ∧ pfaffianEvaluation A s 0 2=0 ∧ pfaffianEvaluation A s 1 2=0) : False := by
  have hp := pfaffianCurvePoint_of_twoRows A t h01 h02 h03 h04 h12 h13 h14
  apply pfaffian_differential_two_conditions_singular A h t ht hp l m
  intro s hs hs'
  obtain ⟨hs01,hs02,hs12⟩ := hz s hs hs'
  rw [pfaffianDifferential_apply]
  funext i
  fin_cases i <;> simp [pfaffianFourDifferential,h01,h02,h03,h04,h12,h13,h14,h23,h24,hs01,hs02,hs12]

theorem pfaffian_singular_zero_matrix (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (t : PfaffianCoordinates F) (ht : t≠0)
    (hzero : ∀ i j : Fin 5, i<j → pfaffianEvaluation A t i j=0) : False := by
  have hp : pfaffianCurvePoint A t := by
    simp [pfaffianCurvePoint,pfaffianFour,hzero 0 1 (by decide),hzero 0 2 (by decide),
      hzero 0 3 (by decide),hzero 0 4 (by decide),hzero 1 2 (by decide),
      hzero 1 3 (by decide),hzero 1 4 (by decide),hzero 2 3 (by decide),
      hzero 2 4 (by decide),hzero 3 4 (by decide)]
  apply pfaffian_differential_two_conditions_singular A h t ht hp 0 0
  intro s _ _
  rw [pfaffianDifferential_apply]
  funext i
  fin_cases i <;> simp [pfaffianFourDifferential,hzero 0 1 (by decide),hzero 0 2 (by decide),
      hzero 0 3 (by decide),hzero 0 4 (by decide),hzero 1 2 (by decide),
      hzero 1 3 (by decide),hzero 1 4 (by decide),hzero 2 3 (by decide),
      hzero 2 4 (by decide),hzero 3 4 (by decide)]

theorem pfaffianLinearKernel_has_nonzero (n : ℕ) (hn : n<5) (L : Fin n → PfaffianCoordinates F →ₗ[F] F) :
    ∃ t : PfaffianCoordinates F, t≠0 ∧ ∀ i, L i t=0 := by
  let U := LinearMap.ker (LinearMap.pi L)
  have hU : 0<Module.finrank F U :=
    (Nat.sub_pos_of_lt hn).trans_le (pfaffianLinearKernel_finrank n L)
  obtain ⟨t,ht⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hU
  exact ⟨t,fun he=>ht (Subtype.ext he),(pfaffianLinearKernel_iff n L t).mp t.property⟩

end SelmerRank
