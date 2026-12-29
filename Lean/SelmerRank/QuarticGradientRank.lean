import SelmerRank.QuarticJacobian

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def BinaryQuartic.coeffs (f : BinaryQuartic R) : Fin 5 → R :=
  ![f.a₀,f.a₁,f.a₂,f.a₃,f.a₄]

def BinaryQuartic.gradientDisc (f : BinaryQuartic R) (i : Fin 5) : R :=
  12*f.I^2*f.gradientI i-2*f.J*f.gradientJ i

theorem BinaryQuartic.gradientI_euler (f : BinaryQuartic R) :
    ∑ i, f.coeffs i*f.gradientI i = 2*f.I := by
  simp [Fin.sum_univ_succ,coeffs,gradientI,I]
  ring

theorem BinaryQuartic.gradientJ_euler (f : BinaryQuartic R) :
    ∑ i, f.coeffs i*f.gradientJ i = 3*f.J := by
  simp [Fin.sum_univ_succ,coeffs,gradientJ,J]
  ring

theorem BinaryQuartic.gradient_minor_sum (f : BinaryQuartic R) (i : Fin 5) :
    ∑ j, f.coeffs j*(f.gradientI i*f.gradientJ j-f.gradientI j*f.gradientJ i) =
      3*f.J*f.gradientI i-2*f.I*f.gradientJ i := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  have h₁ : (∑ j, f.coeffs j*(f.gradientI i*f.gradientJ j)) =
      f.gradientI i*(∑ j, f.coeffs j*f.gradientJ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h₂ : (∑ j, f.coeffs j*(f.gradientI j*f.gradientJ i)) =
      (∑ j, f.coeffs j*f.gradientI j)*f.gradientJ i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h₁,h₂,f.gradientI_euler,f.gradientJ_euler]
  ring

theorem BinaryQuartic.gradientI_tangent (f : BinaryQuartic R) :
    dotProduct f.gradientI f.tangentDiagonal = 0 ∧ dotProduct f.gradientI f.tangentUpper = 0 ∧
      dotProduct f.gradientI f.tangentLower = 0 := by
  refine ⟨?_,?_,?_⟩ <;> simp [dotProduct,Fin.sum_univ_succ,gradientI,tangentDiagonal,tangentUpper,tangentLower] <;> ring

theorem BinaryQuartic.gradientJ_tangent (f : BinaryQuartic R) :
    dotProduct f.gradientJ f.tangentDiagonal = 0 ∧ dotProduct f.gradientJ f.tangentUpper = 0 ∧
      dotProduct f.gradientJ f.tangentLower = 0 := by
  refine ⟨?_,?_,?_⟩ <;> simp [dotProduct,Fin.sum_univ_succ,gradientJ,tangentDiagonal,tangentUpper,tangentLower] <;> ring

variable {F : Type} [Field F]

theorem BinaryQuartic.nonzero_minor_of_smooth (f : BinaryQuartic F)
    (h₂ : (2:F) ≠ 0) (hΔ : f.discInvariant=0) (hgrad : ∃ i, f.gradientDisc i ≠ 0) :
    ∃ i j : Fin 5, f.gradientI i*f.gradientJ j-f.gradientI j*f.gradientJ i ≠ 0 := by
  obtain ⟨i,hi⟩ := hgrad
  have hJ : f.J ≠ 0 := by
    intro he
    have hI : f.I=0 := by
      unfold BinaryQuartic.discInvariant at hΔ
      rw [he,zero_pow (by decide),sub_zero] at hΔ
      have h4 : (4:F) ≠ 0 := by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero h₂ h₂
      exact (pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp ((mul_eq_zero.mp hΔ).resolve_left h4)
    exact hi (by simp [BinaryQuartic.gradientDisc,he,hI])
  by_contra! hh
  have hsum := f.gradient_minor_sum i
  simp only [hh,Finset.sum_const_zero,mul_zero] at hsum
  apply hi
  apply mul_left_cancel₀ hJ
  rw [mul_zero,gradientDisc]
  unfold BinaryQuartic.discInvariant at hΔ
  linear_combination -4*f.I^2*hsum + 2*f.gradientJ i*hΔ

theorem BinaryQuartic.wedge_nonzero_of_smooth (f : BinaryQuartic F)
    (h₂ : (2:F) ≠ 0) (hΔ : f.discInvariant=0) (hgrad : ∃ i, f.gradientDisc i ≠ 0) :
    ∃ i j : Fin 5, 27*(f.wedgeMatrix i j).det ≠ 0 := by
  obtain ⟨i,j,h⟩ := f.nonzero_minor_of_smooth h₂ hΔ hgrad
  exact ⟨i,j,by rwa [f.wedge_identity i j]⟩

end SelmerRank
