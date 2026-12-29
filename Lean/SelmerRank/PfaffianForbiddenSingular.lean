import SelmerRank.PfaffianSingularCharts

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem pfaffian_forbidden_7 (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (hp : PfaffianForbiddenPattern A 6) : False := by
  apply pfaffian_singular_zero_matrix A h (Pi.single 0 1) (pfaffianSingle_ne_zero 0)
  rw [pfaffianEvaluation_single]
  intro i j hij
  have h01 : A.val 0 0 1=0 := hp 0 (by decide)
  have h02 : A.val 0 0 2=0 := hp 1 (by decide)
  have h03 : A.val 0 0 3=0 := hp 2 (by decide)
  have h04 : A.val 0 0 4=0 := hp 3 (by decide)
  have h12 : A.val 0 1 2=0 := hp 4 (by decide)
  have h13 : A.val 0 1 3=0 := hp 5 (by decide)
  have h14 : A.val 0 1 4=0 := hp 6 (by decide)
  have h23 : A.val 0 2 3=0 := hp 7 (by decide)
  have h24 : A.val 0 2 4=0 := hp 8 (by decide)
  have h34 : A.val 0 3 4=0 := hp 9 (by decide)
  fin_cases i <;> fin_cases j <;> simp_all

theorem pfaffian_forbidden_9 (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (hp : PfaffianForbiddenPattern A 8) : False := by
  let t : PfaffianCoordinates F := Pi.single 0 1
  have h01 : pfaffianEvaluation A t 0 1=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 0 (by decide)
  have h02 : pfaffianEvaluation A t 0 2=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 1 (by decide)
  have h03 : pfaffianEvaluation A t 0 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 2 (by decide)
  have h04 : pfaffianEvaluation A t 0 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 3 (by decide)
  have h12 : pfaffianEvaluation A t 1 2=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 4 (by decide)
  have h13 : pfaffianEvaluation A t 1 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 5 (by decide)
  have h14 : pfaffianEvaluation A t 1 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 6 (by decide)
  apply pfaffian_singular_two_rows A h t (pfaffianSingle_ne_zero 0) h01 h02 h03 h04 h12 h13 h14
  intro s
  apply pfaffianEntry_zero_of_support
  intro a
  apply Or.inr
  fin_cases a
  · exact hp 0 (by decide)
  · exact hp 10 (by decide)
  · exact hp 20 (by decide)
  · exact hp 30 (by decide)
  · exact hp 40 (by decide)

theorem pfaffian_forbidden_10 (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (hp : PfaffianForbiddenPattern A 9) : False := by
  let L : Fin 4 → PfaffianCoordinates F →ₗ[F] F :=
    ![LinearMap.proj 2,LinearMap.proj 3,LinearMap.proj 4,pfaffianEntryLinear A 1 4]
  obtain ⟨t,ht,ht'⟩ := pfaffianLinearKernel_has_nonzero 4 (by decide) L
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
  have h14 : pfaffianEvaluation A t 1 4=0 := (pfaffianEntryLinear_apply A 1 4 t).symm.trans (ht' 3)
  apply pfaffian_singular_two_rows A h t ht h01 h02 h03 h04 h12 h13 h14
  intro s
  apply pfaffianEntry_zero_of_support
  intro a
  apply Or.inr
  fin_cases a
  · exact hp 0 (by decide)
  · exact hp 10 (by decide)
  · exact hp 20 (by decide)
  · exact hp 30 (by decide)
  · exact hp 40 (by decide)

theorem pfaffian_forbidden_11 (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (hp : PfaffianForbiddenPattern A 10) : False := by
  let t : PfaffianCoordinates F := Pi.single 0 1
  have h01 : pfaffianEvaluation A t 0 1=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 0 (by decide)
  have h02 : pfaffianEvaluation A t 0 2=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 1 (by decide)
  have h03 : pfaffianEvaluation A t 0 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 2 (by decide)
  have h04 : pfaffianEvaluation A t 0 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 3 (by decide)
  have h12 : pfaffianEvaluation A t 1 2=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 4 (by decide)
  have h13 : pfaffianEvaluation A t 1 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 5 (by decide)
  have h14 : pfaffianEvaluation A t 1 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 6 (by decide)
  have h23 : pfaffianEvaluation A t 2 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 7 (by decide)
  have h24 : pfaffianEvaluation A t 2 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 8 (by decide)
  apply pfaffian_singular_last_entry A h t (pfaffianSingle_ne_zero 0)
    h01 h02 h03 h04 h12 h13 h14 h23 h24 (LinearMap.proj 3) (LinearMap.proj 4)
  intro s hs hs'
  refine ⟨?_,?_,?_⟩
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 0 (by decide))
    · exact Or.inr (hp 10 (by decide))
    · exact Or.inr (hp 20 (by decide))
    · exact Or.inl hs
    · exact Or.inl hs'
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 1 (by decide))
    · exact Or.inr (hp 11 (by decide))
    · exact Or.inr (hp 21 (by decide))
    · exact Or.inl hs
    · exact Or.inl hs'
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 4 (by decide))
    · exact Or.inr (hp 14 (by decide))
    · exact Or.inr (hp 24 (by decide))
    · exact Or.inl hs
    · exact Or.inl hs'

theorem pfaffian_forbidden_12 (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (hp : PfaffianForbiddenPattern A 11) : False := by
  let t : PfaffianCoordinates F := Pi.single 0 1
  have h01 : pfaffianEvaluation A t 0 1=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 0 (by decide)
  have h02 : pfaffianEvaluation A t 0 2=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 1 (by decide)
  have h03 : pfaffianEvaluation A t 0 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 2 (by decide)
  have h04 : pfaffianEvaluation A t 0 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 3 (by decide)
  have h12 : pfaffianEvaluation A t 1 2=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 4 (by decide)
  have h13 : pfaffianEvaluation A t 1 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 5 (by decide)
  have h14 : pfaffianEvaluation A t 1 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 6 (by decide)
  have h23 : pfaffianEvaluation A t 2 3=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 7 (by decide)
  have h24 : pfaffianEvaluation A t 2 4=0 := by
    rw [show t=Pi.single 0 1 from rfl,pfaffianEvaluation_single]
    exact hp 8 (by decide)
  apply pfaffian_singular_last_entry A h t (pfaffianSingle_ne_zero 0)
    h01 h02 h03 h04 h12 h13 h14 h23 h24 (LinearMap.proj 4) (pfaffianEntryLinear A 1 2)
  intro s hs hs'
  refine ⟨?_,?_,?_⟩
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 0 (by decide))
    · exact Or.inr (hp 10 (by decide))
    · exact Or.inr (hp 20 (by decide))
    · exact Or.inr (hp 30 (by decide))
    · exact Or.inl hs
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (hp 1 (by decide))
    · exact Or.inr (hp 11 (by decide))
    · exact Or.inr (hp 21 (by decide))
    · exact Or.inr (hp 31 (by decide))
    · exact Or.inl hs
  · exact (pfaffianEntryLinear_apply A 1 2 s).symm.trans hs'

end SelmerRank
