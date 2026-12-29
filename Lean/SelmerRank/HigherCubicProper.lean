import SelmerRank.HigherCubicFlexDescent

/-! Characteristic-free proper changes of a short ternary cubic,
with the explicit exclusions of characteristics two and three. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix SelmerRank.CubicFlex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]
local notation "M" => Matrix (Fin 3) (Fin 3) F

def cubicProper (A B : F) (g : M) : Prop :=
  ∀ w : Fin 3 → F, cubicValue (cubicWeierstrassCoordinates A B) (g *ᵥ w) =
    g.det * cubicValue (cubicWeierstrassCoordinates A B) w

theorem cubic_proper_eval (A B : F) (g : M) (hg : cubicProper A B g) (x y z : F) :
    form A B (g 0 0*x+g 0 1*y+g 0 2*z) (g 1 0*x+g 1 1*y+g 1 2*z)
      (g 2 0*x+g 2 1*y+g 2 2*z) = g.det * form A B x y z := by
  have h := hg ![x,y,z]
  rw [cubic_section_value,cubic_section_value] at h
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three] using h

theorem cubic_proper_mul (A B : F) (g h : M) (hg : cubicProper A B g)
    (hh : cubicProper A B h) : cubicProper A B (g*h) := by
  intro w
  rw [←mulVec_mulVec,hg,hh,Matrix.det_mul,mul_assoc]

theorem cubic_proper_inv (A B : F) (g : M) (hd : g.det ≠ 0)
    (hg : cubicProper A B g) : cubicProper A B g⁻¹ := by
  intro w
  apply mul_left_cancel₀ hd
  rw [←hg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec,←mul_assoc,←Matrix.det_mul,
    Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hd),Matrix.det_one,one_mul]

theorem cubic_proper_flex (A B x y a b D : F) (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hd : D ≠ 0) (h : ∀ t, form A B (x+a*t) (y+b*t) 1 = D * t^3) :
    psi A B x = 0 ∧ y^2 = rhs A B x := by
  unfold form at h
  have he : y^2 = rhs A B x := by unfold rhs; linear_combination -h 0
  have h3 : a^3 = D := by
    apply mul_left_cancel₀ (mul_ne_zero h₂ h₃)
    linear_combination h 2 - 3*h 1 + 3*h 0 - h (-1)
  have ha : a ≠ 0 := fun hz => hd (by rw [←h3,hz]; ring)
  have h1 : a*(3*x^2+A) = 2*y*b := by
    apply mul_left_cancel₀ h₂
    linear_combination h 1 - h (-1) - 2*h3
  have h2 : 3*x*a^2 = b^2 := by
    apply mul_left_cancel₀ h₂
    linear_combination h 1 + h (-1) - 2*h 0
  refine ⟨?_,he⟩
  rw [psi_eq,←he]
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination 4*y^2*h2 - (a*(3*x^2+A)+2*y*b)*h1

theorem cubic_proper_finite (A B : F) (g : M) (hd : g.det ≠ 0) (hg : cubicProper A B g)
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (hz : g 2 1 ≠ 0) :
    ∃ x y, psi A B x = 0 ∧ y^2 = rhs A B x ∧ g 0 1 = x * g 2 1 ∧ g 1 1 = y * g 2 1 := by
  let x := g 0 1 / g 2 1
  let y := g 1 1 / g 2 1
  let a := g 0 0 - x*g 2 0
  let b := g 1 0 - y*g 2 0
  have hx : g 0 1 = x * g 2 1 := (div_mul_cancel₀ _ hz).symm
  have hy : g 1 1 = y * g 2 1 := (div_mul_cancel₀ _ hz).symm
  have h (t : F) : form A B (x+a*t) (y+b*t) 1 = g.det*t^3 := by
    let u := (1-g 2 0*t)/g 2 1
    have h0 := cubic_proper_eval A B g hg t u 0
    rw [show g 0 0*t+g 0 1*u+g 0 2*0 = x+a*t by
          rw [hx]; unfold u a; field_simp; ring,
        show g 1 0*t+g 1 1*u+g 1 2*0 = y+b*t by
          rw [hy]; unfold u b; field_simp; ring,
        show g 2 0*t+g 2 1*u+g 2 2*0 = 1 by unfold u; field_simp; ring,
        show form A B t u 0 = t^3 by unfold form; ring] at h0
    exact h0
  obtain ⟨h1,h2⟩ := cubic_proper_flex A B x y a b _ h₂ h₃ hd h
  exact ⟨x,y,h1,h2,hx,hy⟩

theorem cubic_proper_origin (A B : F) (g : M) (hd : g.det ≠ 0)
    (hg : cubicProper A B g) (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hz : g 2 1 = 0) : ∃ c : F, g = c • (1:M) := by
  have h := cubic_proper_eval A B g hg
  have hx : g 0 1 = 0 := by
    have h0 := h 0 1 0
    simp [form,hz] at h0
    exact h0
  simp only [form,hx,hz,zero_mul,add_zero] at h
  have he : g 1 1 ^ 2 * g 2 2 = g.det := by
    apply mul_left_cancel₀ h₂
    linear_combination 2*h 0 0 1 - h 0 1 1 - h 0 (-1) 1
  have hk : g 1 1 ≠ 0 := by
    intro eq
    exact hd (by rw [←he,eq]; ring)
  have hw : g 2 2 ≠ 0 := by
    intro eq
    exact hd (by rw [←he,eq]; ring)
  have hc : g 2 0 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero h₂ (pow_ne_zero 2 hk))
    linear_combination 2*h 1 0 0 - h 1 1 0 - h 1 (-1) 0
  simp only [hc,zero_mul,zero_add] at h
  have hv : g 1 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h₂) (mul_ne_zero hk hw))
    linear_combination h 0 (-1) 1 - h 0 1 1
  simp only [hv,zero_mul,add_zero] at h
  have hb : g 1 0 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h₂) (mul_ne_zero hk hw))
    linear_combination h 1 (-1) 1 - h 1 1 1
  have hdet : g.det = g 0 0 * g 1 1 * g 2 2 := by
    rw [Matrix.det_fin_three,hx,hz,hb,hc,hv]
    ring
  have ha : g 0 0 = g 1 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hk hw)
    linear_combination -he-hdet
  have hw' : g 2 2 = g 1 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    have h0 := h 1 0 0
    rw [ha] at h0
    linear_combination he - h0
  simp only [hb,ha,hw',zero_mul,zero_add] at h
  have hu : g 0 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h₂ h₃) (pow_ne_zero 2 hk))
    linear_combination h 1 0 1 + h (-1) 0 1 - 2*h 0 0 1
  refine ⟨g 1 1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hx,hz,hb,hc,hv,ha,hw',hu]


theorem cubic_proper_trans (A B u v m : F)
    (he : v^2 = rhs A B u) (hm : 2*v*m = 3*u^2+A) (hs : m^2 = 3*u) :
    cubicProper A B (CubicFlex.trans u v m) := by
  intro w
  rw [cubic_section_value,cubic_section_value,trans_det]
  let t := w 0-u*w 2
  let s := w 1-v*w 2-m*t
  have h := trans_identity A B u v m he hm hs t s (w 2)
  rw [show u*w 2+t = w 0 by unfold t; ring,show v*w 2+m*t+s = w 1 by unfold s; ring] at h
  rw [←h]
  congr 1 <;> simp [CubicFlex.trans,s,t,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem cubic_proper_factor (A B : F) (g : M) (hd : g.det ≠ 0) (hg : cubicProper A B g)
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hs : ∀ x, rhs A B x = 0 → 3*x^2+A ≠ 0) (hz : g 2 1 ≠ 0) :
    ∃ u v m c : F, v^2 = rhs A B u ∧ 2*v*m = 3*u^2+A ∧ m^2=3*u ∧
      g = c • CubicFlex.trans u v m := by
  obtain ⟨u,y,hψ,hy,hx,hy'⟩ := cubic_proper_finite A B g hd hg h₂ h₃ hz
  let v := -y
  have hv : v^2 = rhs A B u := by rw [show v = -y from rfl,neg_sq,hy]
  have hv₀ : v ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),eq_comm] at hv
    rw [psi_eq,hv,mul_zero,zero_sub,neg_eq_zero] at hψ
    exact hs u hv (sq_eq_zero_iff.mp hψ)
  let m := (3*u^2+A)/(2*v)
  have hm : 2*v*m = 3*u^2+A := mul_div_cancel₀ _ (mul_ne_zero h₂ hv₀)
  have hm' : m^2 = 3*u := by
    rw [psi_eq,←hv] at hψ
    unfold m
    field_simp
    linear_combination -hψ
  let T := CubicFlex.trans u v m
  have hT : T.det ≠ 0 := by rw [show T = CubicFlex.trans u v m from rfl,trans_det]; exact pow_ne_zero 3 (mul_ne_zero h₂ hv₀)
  have hi : (T⁻¹*g).det ≠ 0 := by
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero hT) hd
  have he : (T⁻¹*g) 2 1 = 0 := by
    have hc : g *ᵥ Pi.single 1 1 = g 2 1 • (T *ᵥ Pi.single 1 1) := by
      rw [mulVec_single_one,mulVec_single_one]
      funext i
      fin_cases i <;> simp [T,CubicFlex.trans,v,hx,hy',mul_comm]
    have h : (T⁻¹*g) *ᵥ Pi.single 1 1 = g 2 1 • Pi.single 1 1 := by
      rw [←mulVec_mulVec,hc,mulVec_smul,mulVec_mulVec,
        Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT),one_mulVec]
    rw [mulVec_single_one] at h
    exact (congrFun h 2).trans (by simp)
  obtain ⟨c,hc⟩ := cubic_proper_origin A B _ hi
    (cubic_proper_mul _ _ _ _ (cubic_proper_inv _ _ _ hT (cubic_proper_trans _ _ _ _ _ hv hm hm')) hg)
    h₂ h₃ he
  refine ⟨u,v,m,c,hv,hm,hm',?_⟩
  have h := congrArg (fun Z => T*Z) hc
  rw [←mul_assoc,Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT),Matrix.one_mul,
    mul_smul_comm,Matrix.mul_one] at h
  exact h


end SelmerRank.HigherRecord
