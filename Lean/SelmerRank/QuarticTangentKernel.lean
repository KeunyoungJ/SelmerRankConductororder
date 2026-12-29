import SelmerRank.QuarticGradientRank

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem BinaryQuartic.gradientI_wedge (f : BinaryQuartic R) (i j : Fin 5) :
    f.gradientI ᵥ* f.wedgeMatrix i j = ![0,0,0,f.gradientI i,f.gradientI j] := by
  funext k
  fin_cases k
  · exact f.gradientI_tangent.1
  · exact f.gradientI_tangent.2.1
  · exact f.gradientI_tangent.2.2
  · change (∑ l, f.gradientI l*(if l=i then 1 else 0))=_
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  · change (∑ l, f.gradientI l*(if l=j then 1 else 0))=_
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp

theorem BinaryQuartic.gradientJ_wedge (f : BinaryQuartic R) (i j : Fin 5) :
    f.gradientJ ᵥ* f.wedgeMatrix i j = ![0,0,0,f.gradientJ i,f.gradientJ j] := by
  funext k
  fin_cases k
  · exact f.gradientJ_tangent.1
  · exact f.gradientJ_tangent.2.1
  · exact f.gradientJ_tangent.2.2
  · change (∑ l, f.gradientJ l*(if l=i then 1 else 0))=_
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  · change (∑ l, f.gradientJ l*(if l=j then 1 else 0))=_
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp

variable {F : Type} [Field F]

/-- The Lie action spans the actual differential kernel at every smooth
arrival of the binary quartic discriminant hypersurface away from 2. -/
theorem BinaryQuartic.tangentKernel_of_smooth (f : BinaryQuartic F) (h₂ : (2:F) ≠ 0)
    (hΔ : f.discInvariant=0) (hgrad : ∃ i, f.gradientDisc i ≠ 0) (x : Fin 5 → F)
    (hI : dotProduct f.gradientI x = 0) (hJ : dotProduct f.gradientJ x = 0) :
    ∃ a b c : F, ∀ k, x k=a*f.tangentDiagonal k+b*f.tangentUpper k+c*f.tangentLower k := by
  obtain ⟨i,j,hm⟩ := f.nonzero_minor_of_smooth h₂ hΔ hgrad
  let M := f.wedgeMatrix i j
  have hdet : M.det ≠ 0 := by
    intro he
    apply hm
    rw [← f.wedge_identity i j,show (f.wedgeMatrix i j).det=0 from he,mul_zero]
  let z := M⁻¹ *ᵥ x
  have hz : M *ᵥ z = x := by
    unfold z
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
  have hi := congrArg (dotProduct f.gradientI) hz
  have hj := congrArg (dotProduct f.gradientJ) hz
  rw [Matrix.dotProduct_mulVec,show f.gradientI ᵥ* M = _ from f.gradientI_wedge i j,hI] at hi
  rw [Matrix.dotProduct_mulVec,show f.gradientJ ᵥ* M = _ from f.gradientJ_wedge i j,hJ] at hj
  have h₁ : f.gradientI i*z 3+f.gradientI j*z 4=0 := by
    simpa [dotProduct,Fin.sum_univ_succ] using hi
  have h₂' : f.gradientJ i*z 3+f.gradientJ j*z 4=0 := by
    simpa [dotProduct,Fin.sum_univ_succ] using hj
  have h₃ : z 3=0 := by
    apply mul_left_cancel₀ hm
    rw [mul_zero]
    linear_combination f.gradientJ j*h₁-f.gradientI j*h₂'
  have h₄ : z 4=0 := by
    apply mul_left_cancel₀ hm
    rw [mul_zero]
    linear_combination f.gradientI i*h₂'-f.gradientJ i*h₁
  refine ⟨z 0,z 1,z 2,fun k => ?_⟩
  have he := congrFun hz k
  rw [← he]
  simp [M,Matrix.mulVec,dotProduct,BinaryQuartic.wedgeMatrix,Fin.sum_univ_succ,h₃,h₄]
  ring

end SelmerRank
