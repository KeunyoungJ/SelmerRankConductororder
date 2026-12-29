import SelmerRank.HigherCubicFlexExists

/-! The kernel direction of the Hessian at a smooth flex gives the
first column of the short-form basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]
local notation "V" => Fin 3 → F
local notation "M" => Matrix (Fin 3) (Fin 3) F

def flexColumns (b p d : V) : M := Matrix.of fun i j => ![b,p,d] j i

theorem flex_columns_mul (b p d w : V) :
    flexColumns b p d *ᵥ w = w 0 • b + w 1 • p + w 2 • d := by
  funext i
  simp [flexColumns,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

theorem cubic_euler (a : Fin 10 → F) (x : V) :
    cubicGradient a x ⬝ᵥ x = 3*cubicValue a x := by
  simp [cubic_gradient_entries,cubic_value,dotProduct,Fin.sum_univ_three]
  ring

theorem flex_hessian_pair (a : Fin 10 → F) (h₂ : (2:F) ≠ 0) (p b : V)
    (hb : cubicHessian a p *ᵥ b = 0) :
    cubicGradient a p ⬝ᵥ b = 0 ∧ cubicGradient a b ⬝ᵥ p = 0 := by
  have he : cubicHessian a b *ᵥ p = 0 := (cubic_hessian_swap _ _ _).trans hb
  constructor
  · apply (mul_eq_zero.mp (show 2*(cubicGradient a p ⬝ᵥ b) = 0 from ?_)).resolve_left h₂
    rw [←smul_eq_mul,←smul_dotProduct,←cubic_hessian_self,dotProduct_comm,
      ←Matrix.dotProduct_transpose_mulVec,cubic_hessian_symm,hb,dotProduct_zero]
  · apply (mul_eq_zero.mp (show 2*(cubicGradient a b ⬝ᵥ p) = 0 from ?_)).resolve_left h₂
    rw [←smul_eq_mul,←smul_dotProduct,←cubic_hessian_self,dotProduct_comm,
      ←Matrix.dotProduct_transpose_mulVec,cubic_hessian_symm,he,dotProduct_zero]

theorem flex_columns_det (a : Fin 10 → F) (h₂ : (2:F) ≠ 0) (p b d : V)
    (hp : cubicValue a p = 0) (hg : cubicGradient a p ≠ 0)
    (hb : b ≠ 0) (hH : cubicHessian a p *ᵥ b = 0) (hd : cubicGradient a p ⬝ᵥ d ≠ 0) :
    (flexColumns b p d).det ≠ 0 := by
  intro e
  obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  rw [flex_columns_mul] at he
  have hl := congrArg (fun z => cubicGradient a p ⬝ᵥ z) he
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    (flex_hessian_pair a h₂ p b hH).1,cubic_euler,hp,mul_zero,smul_zero,smul_zero,
    zero_add,zero_add,dotProduct_zero] at hl
  have h₂' := (smul_eq_zero.mp hl).resolve_right hd
  rw [h₂',zero_smul,add_zero] at he
  have hm := congrArg (fun z => cubicHessian a p *ᵥ z) he
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hH,cubic_hessian_self,
    smul_zero,zero_add,mulVec_zero] at hm
  have h₁ := (smul_eq_zero.mp hm).resolve_right (smul_ne_zero h₂ hg)
  rw [h₁,zero_smul,add_zero] at he
  have h₀ := (smul_eq_zero.mp he).resolve_right hb
  exact hw (by funext i; fin_cases i
               · exact h₀
               · exact h₁
               · exact h₂')

theorem flex_gradient_nonzero (b p d : V) (hd : (flexColumns b p d).det ≠ 0)
    (g : V) (hg : g ≠ 0) (hb : g ⬝ᵥ b = 0) (hp : g ⬝ᵥ p = 0) : g ⬝ᵥ d ≠ 0 := by
  intro e
  apply hg
  have h : (flexColumns b p d).transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hd
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  funext i
  fin_cases i
  · exact (dotProduct_comm b g).trans hb
  · exact (dotProduct_comm p g).trans hp
  · exact (dotProduct_comm d g).trans e

theorem flex_value_nonzero [IsAlgClosed F] (a : Fin 10 → F) (h₂ : (2:F) ≠ 0)
    (hs : ∀ x : V, x ≠ 0 → ¬cubicSingular a x) (p b d : V)
    (hp : cubicValue a p = 0) (hg : cubicGradient a p ≠ 0)
    (hb : b ≠ 0) (hH : cubicHessian a p *ᵥ b = 0) (hd : cubicGradient a p ⬝ᵥ d ≠ 0) :
    cubicValue a b ≠ 0 := by
  intro e
  have hdet := flex_columns_det a h₂ p b d hp hg hb hH hd
  obtain ⟨h₁,h₂'⟩ := flex_hessian_pair a h₂ p b hH
  have hgb : cubicGradient a b ≠ 0 := fun he => hs b hb ⟨e,he⟩
  have h₃ : cubicGradient a b ⬝ᵥ b = 0 := by rw [cubic_euler,e,mul_zero]
  have hm := flex_gradient_nonzero b p d hdet _ hgb h₃ h₂'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(cubicGradient a p ⬝ᵥ d)/(cubicGradient a b ⬝ᵥ d)) (by decide : 0<2)
  have hu : p+t • b ≠ 0 := by
    intro e'
    have h := congrArg (fun x => cubicHessian a p *ᵥ x) e'
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,hH,smul_zero,add_zero,mulVec_zero,cubic_hessian_self] at h
    exact smul_ne_zero h₂ hg h
  apply hs _ hu
  refine ⟨by rw [cubic_polar,hp,e,h₁,h₂']; ring,?_⟩
  rw [cubic_polar_gradient,hH,smul_zero,add_zero]
  by_contra h
  apply flex_gradient_nonzero b p d hdet _ h
  · rw [add_dotProduct,smul_dotProduct,h₁,h₃,smul_zero,zero_add]
  · rw [add_dotProduct,smul_dotProduct,cubic_euler,hp,h₂',mul_zero,smul_zero,add_zero]
  · rw [add_dotProduct,smul_dotProduct,smul_eq_mul,ht,div_mul_cancel₀ _ hm,add_neg_cancel]


theorem flex_basis [IsAlgClosed F] (a : Fin 10 → F) (h₂ : (2:F) ≠ 0)
    (hs : ∀ x : V, x ≠ 0 → ¬cubicSingular a x) :
    ∃ p b d : V, cubicValue a p = 0 ∧ cubicHessian a p *ᵥ b = 0 ∧
      (flexColumns b p d).det ≠ 0 ∧ cubicGradient a p ⬝ᵥ d ≠ 0 ∧ cubicValue a b ≠ 0 := by
  obtain ⟨p,hp,he,hd⟩ := cubic_flex_exists a
  have hg : cubicGradient a p ≠ 0 := fun h => hs p hp ⟨he,h⟩
  obtain ⟨b,hb,hH⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
  let d : V := Pi.single i 1
  have h : cubicGradient a p ⬝ᵥ d ≠ 0 := by simpa [d] using hi
  exact ⟨p,b,d,he,hH,flex_columns_det a h₂ p b d he hg hb hH h,h,
    flex_value_nonzero a h₂ hs p b d he hg hb hH h⟩


end SelmerRank.HigherRecord
