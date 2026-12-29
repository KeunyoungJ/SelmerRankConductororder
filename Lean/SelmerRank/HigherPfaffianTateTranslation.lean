import SelmerRank.HigherPfaffianTate

/-! The two matrices for translation on the Tate equation
Y² + (1−t)XY − tY = X³ − tX². -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
open WeilPairAction
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F]

def tateSpan (t : F) : Mat 5 F :=
  !![-t,1-2*t,1,2-t,1;-t^2,t*(1-t),t,t,0;-t^3,t^2*(1-t),t^2,0,0;
    -t^3,t^2,t^2,0,0;-t^4,t^3,0,0,0]

def tateQuad (t : F) : Mat 5 F :=
  !![t^2,t,0,t,-1;-t^3,t-2*t^2,t,-t,0;2*t^3-t^4,3*t^2-2*t^3-t,t^2-t,t,0;
    0,-t^2+t^3,-t^2,0,0;-t^4,t^2-t^3,t^2,0,0]

theorem tate_translation_det (t : F) :
    (tateSpan t).det = -t^10 ∧ (tateQuad t).det = t^10 := by
  constructor
  · rw [det_succ_column _ (4:Fin 5),Fin.sum_univ_five]
    simp [tateSpan,det_succ_column _ (3:Fin 4),Fin.sum_univ_four,det_fin_three,submatrix_apply,Fin.succAbove]
    ring
  · rw [det_succ_column _ (4:Fin 5),Fin.sum_univ_five]
    simp [tateQuad,det_succ_column _ (3:Fin 4),Fin.sum_univ_four,det_fin_three,submatrix_apply,Fin.succAbove]
    ring

theorem tate_translation_form (t : F) (x : Fin 5 → F) :
    (tateQuad t).transpose * tateForm (1-t) t (tateSpan t *ᵥ x) * tateQuad t =
      (-t^6) • tateForm (1-t) t x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tateSpan,tateQuad,tateForm,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;>
    ring


theorem tate_conjugate (M N M₀ N₀ : (Fin 5 → F) → Mat 5 F)
    (S T J L G H : Mat 5 F) (c d ω : F)
    (hS : IsUnit S.det) (hJ : IsUnit J.det) (hc : c ≠ 0)
    (h₁ : ∀ x, J.transpose * M (S *ᵥ x) * J = c • M₀ x)
    (h₂ : ∀ x, L.transpose * N (T *ᵥ x) * L = d • N₀ x)
    (h₃ : ∀ x, H.transpose * N₀ (G *ᵥ x) * H = ω • M₀ x) (x : Fin 5 → F) :
    let Q := L * H * J⁻¹
    Q.transpose * N ((T * G * S⁻¹) *ᵥ x) * Q = (d * ω / c) • M x := by
  let y := S⁻¹ *ᵥ x
  have he : S *ᵥ y = x := by
    rw [show y = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ hS,one_mulVec]
  have hh := h₁ y
  rw [he] at hh
  dsimp only
  rw [←mulVec_mulVec _ (T*G),←mulVec_mulVec _ T,transpose_mul,transpose_mul]
  let Z := N (T *ᵥ (G *ᵥ y))
  have eq₁ : H.transpose * (L.transpose * Z * L) * H = (d*ω) • M₀ y := by
    rw [show L.transpose * Z * L = _ from h₂ _,Matrix.mul_smul,Matrix.smul_mul,h₃,smul_smul]
  have eq₂ : (J⁻¹).transpose * M₀ y * J⁻¹ = c⁻¹ • M x := by
    rw [← inv_smul_smul₀ hc (M₀ y),←hh,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,mul_nonsing_inv _ hJ,
      transpose_one,one_mul,Matrix.mul_assoc,mul_nonsing_inv _ hJ,mul_one]
  calc
    _ = (J⁻¹).transpose * (H.transpose * (L.transpose * Z * L) * H) * J⁻¹ := by
      simp only [Z,y,Matrix.mul_assoc]
    _ = _ := by rw [eq₁,Matrix.mul_smul,Matrix.smul_mul,eq₂,smul_smul,div_eq_mul_inv]


theorem tate_translation_lift [CharZero F] (A B p q m u t : F)
    (hu : u ≠ 0) (ht : t ≠ 0) (h : q^2=p^3+A*p+B) (hm : 2*m*q=3*p^2+A)
    (hk : m^2-3*p=t*u^2) (hj : 2*m=(1-t)*u) (hq : 2*q= -t*u^3) :
    let S := tateShift p q m u
    let x := SectionKernel.pfaffianSection A B
    ∃ a : PfaffianWeilGroup.Kernel F, PfaffianWeilGroup.project a • x = x ∧
      a.val.2.val = (-t^6)⁻¹ • (S * tateSpan t * S⁻¹) := by
  let S := tateShift p q m u
  let J := tateBasis p q m u
  let x := SectionKernel.pfaffianSection A B
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr ((tate_shift_det p q m u).1.trans_ne (pow_ne_zero _ hu))
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr ((tate_shift_det p q m u).2.trans_ne (pow_ne_zero _ hu))
  have hc : u^7 ≠ 0 := pow_ne_zero _ hu
  have hd : (S * tateSpan t * S⁻¹).det * (J * tateQuad t * J⁻¹).det^2 = (-t^6)^5 := by
    simp only [S,J,det_mul,det_nonsing_inv,Ring.inverse_eq_inv,(tate_shift_det p q m u).1,
      (tate_shift_det p q m u).2,(tate_translation_det t).1,(tate_translation_det t).2]
    field_simp
  refine pfaffian_form_lift x x _ _ _ (neg_ne_zero.mpr (pow_ne_zero _ ht)) hd fun z => ?_
  have htate := tate_change A B p q m u (1-t) t h hm hk hj hq
  have he := tate_conjugate (pfaffianForm x) (pfaffianForm x) (tateForm (1-t) t)
    (tateForm (1-t) t) S S J J _ _ _ _ _ hS hJ hc htate htate
    (tate_translation_form t) z
  rw [mul_div_cancel_left₀ _ hc] at he
  exact he

end SelmerRank.HigherSiegel
