import SelmerRank.ClassTwistFlags
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace
open scoped NumberField Classical

namespace SelmerRank

theorem normBit_ringEquiv {F L : Type} [Field F] [Field L] (e : F ≃+* L)
    (d a : Fˣ) :
    normBit (Units.map e.toMonoidHom d) (Units.map e.toMonoidHom a) = normBit d a := by
  have he : Units.map e.toMonoidHom a ∈ quadraticNorms (Units.map e.toMonoidHom d) ↔ a ∈ quadraticNorms d := by
    constructor
    · rintro ⟨x,y,h⟩
      refine ⟨e.symm x,e.symm y,?_⟩
      have hh := congrArg e.symm h
      change e.symm (x^2-e (d:F)*y^2) = e.symm (e (a:F)) at hh
      simpa using hh
    · rintro ⟨x,y,h⟩
      refine ⟨e x,e y,?_⟩
      have hh := congrArg e h
      change (e x)^2 - e (d:F)*(e y)^2 = e (a:F)
      simpa using hh
  simp only [normBit,he]

theorem realQuadraticNorm_iff (d a : ℝˣ) :
    a ∈ quadraticNorms d ↔ 0 < (d:ℝ) ∨ 0 < (a:ℝ) := by
  constructor
  · rintro ⟨x,y,h⟩
    by_cases hd : 0 < (d:ℝ)
    · exact Or.inl hd
    · right
      have ha : 0 ≤ (a:ℝ) := by
        rw [← h]
        exact sub_nonneg_of_le ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) (sq_nonneg y)).trans (sq_nonneg x))
      exact lt_of_le_of_ne ha a.ne_zero.symm
  · rintro (hd|ha)
    · let z := Real.sqrt (d:ℝ)
      have hz : z^2 = (d:ℝ) := Real.sq_sqrt hd.le
      have hzn : z ≠ 0 := (Real.sqrt_pos.2 hd).ne'
      refine ⟨((a:ℝ)+1)/2,(1-(a:ℝ))/(2*z),?_⟩
      rw [← hz]
      field_simp
      ring
    · exact ⟨Real.sqrt (a:ℝ),0,by simp [Real.sq_sqrt ha.le]⟩

theorem realNormBit (d a : ℝˣ) :
    normBit d a = if (d:ℝ) < 0 ∧ (a:ℝ) < 0 then 1 else 0 := by
  rw [normBit,realQuadraticNorm_iff]
  by_cases hd : (d:ℝ) < 0 <;> by_cases ha : (a:ℝ) < 0
  · simp [hd,ha,not_lt_of_gt hd,not_lt_of_gt ha]
  · have hp := lt_of_le_of_ne (le_of_not_gt ha) a.ne_zero.symm
    simp [hd,ha,hp]
  · have hp := lt_of_le_of_ne (le_of_not_gt hd) d.ne_zero.symm
    simp [hd,hp]
  · have hp := lt_of_le_of_ne (le_of_not_gt hd) d.ne_zero.symm
    simp [hd,hp]

theorem complexNormBit (d a : ℂˣ) : normBit d a = 0 := by
  rw [normBit_eq_zero]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a:ℂ) (by decide : 0 < 2)
  exact ⟨x,0,by simpa using hx⟩

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem archHilbertBit_real (w : InfinitePlace K) (hw : w.IsReal) (d a : Kˣ) :
    archHilbertBit w d a =
      if w.embedding_of_isReal hw (d:K) < 0 ∧ w.embedding_of_isReal hw (a:K) < 0 then 1 else 0 := by
  rw [archHilbertBit,← normBit_ringEquiv (Completion.ringEquivRealOfIsReal hw),realNormBit]
  congr 1
  change (Completion.extensionEmbeddingOfIsReal hw ((WithAbs.equiv w.1).symm (d:K)) < 0 ∧
    Completion.extensionEmbeddingOfIsReal hw ((WithAbs.equiv w.1).symm (a:K)) < 0) = _
  simp

omit [NumberField K] in
theorem archHilbertBit_complex (w : InfinitePlace K) (hw : w.IsComplex) (d a : Kˣ) :
    archHilbertBit w d a = 0 := by
  rw [archHilbertBit,← normBit_ringEquiv (Completion.ringEquivComplexOfIsComplex hw)]
  exact complexNormBit _ _

end SelmerRank
