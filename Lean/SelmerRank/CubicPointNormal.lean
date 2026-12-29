import SelmerRank.CubicPointShape

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

variable {K : Type} [Field K] [NumberField K]
namespace TernaryCubic

theorem transform_disc (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F) (hg : g.det ≠ 0) :
    ternaryCubicDiscriminant (f.transform g).coordinates = ternaryCubicDiscriminant f.coordinates := by
  obtain ⟨h4,h6⟩ := ternaryCubicTransform_c4c6 v hInv f g hg
  rw [ternaryCubic_discriminant_invariants,ternaryCubic_discriminant_invariants,h4,h6]

variable [CharZero F]

theorem soluble_normalForm (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (hp : f.HasPoint) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      ((∃ A B : F, f.transform g = ofCoordinates (ternaryCubicWeierstrass A B)) ∨
       (∃ A p q : F, f.transform g = slopeModel A p q)) := by
  obtain ⟨g,hg,h0⟩ := first_point hp
  obtain ⟨u,hu,h0',h1',h2'⟩ := tangent_normalize _ h0
    ((transform_disc v hInv f g hg).trans_ne hd)
  obtain ⟨s,hs,c,h,i,j,k,he⟩ := pointed_normalize _ h0' h1' h2'
  let m := g*u*s
  have hm : m.det ≠ 0 := by
    rw [show m=g*u*s from rfl,det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero hg hu) hs
  have he' : f.transform m = pointed c h i j k := by
    unfold m
    rw [←transform_mul,←transform_mul]
    exact he
  by_cases hc : c = 0
  · subst c
    have hh : h ≠ 0 := by
      intro hz
      have hn := (transform_disc v hInv f m hm).trans_ne hd
      rw [he',pointed,coordinates_ofCoordinates] at hn
      exact hn (ternaryCubicDiscriminant_zero_line _ rfl rfl rfl hz)
    obtain ⟨w,hw,A,B,hf⟩ := flex_normalize h i j k hh
    refine ⟨m*w,by rw [det_mul]; exact mul_ne_zero hm hw,Or.inl ⟨A,B,?_⟩⟩
    rwa [←transform_mul,he']
  · obtain ⟨w,hw,hw'⟩ := slope_rescale c h i j k hc
    obtain ⟨t,ht,A,p,q,hf⟩ := slope_normalize (h/c) i (c*j) (c^2*k)
    refine ⟨m*w*t,by rw [det_mul,det_mul]; exact mul_ne_zero (mul_ne_zero hm hw) ht,
      Or.inr ⟨A,p,q,?_⟩⟩
    rwa [←transform_mul,←transform_mul,he',hw']

/-- Once the short invariant pair is fixed, a soluble cubic is represented
either by the flex model or by the slope model of an actual point. -/
theorem soluble_shortModel (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (hp : f.HasPoint) (A B : F) (hD : 4*A^3+27*B^2 ≠ 0)
    (ha : ternaryCubic_c4 f.coordinates = -48*A)
    (hb : ternaryCubic_c6 f.coordinates = -864*B) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      (f.transform g = ofCoordinates (ternaryCubicWeierstrass A B) ∨
       ∃ p q : F, q^2 = p^3 + A*p + B ∧ f.transform g = slopeModel A p q) := by
  have hd : ternaryCubicDiscriminant f.coordinates ≠ 0 := by
    rw [ternaryCubic_discriminant_invariants,ha,hb,show
      -8*((-48*A)^3-(-864*B)^2) = 221184*(4*A^3+27*B^2) by ring]
    exact mul_ne_zero (by norm_num) hD
  obtain ⟨g,hg,he⟩ := soluble_normalForm v hInv f hp hd
  obtain ⟨h4,h6⟩ := ternaryCubicTransform_c4c6 v hInv f g hg
  rw [ha] at h4
  rw [hb] at h6
  refine ⟨g,hg,?_⟩
  rcases he with ⟨A',B',he⟩|⟨A',p,q,he⟩
  · rw [he,coordinates_ofCoordinates,ternaryCubic_c4_section] at h4
    rw [he,coordinates_ofCoordinates,ternaryCubic_c6_section] at h6
    have ha' : A'=A := mul_left_cancel₀ (by norm_num : (-48:F) ≠ 0) h4
    have hb' : B'=B := mul_left_cancel₀ (by norm_num : (-864:F) ≠ 0) h6
    exact .inl (by rwa [ha',hb'] at he)
  · obtain ⟨ha',hb'⟩ := slopeModel_invariants A' p q
    rw [he,ha'] at h4
    rw [he,hb'] at h6
    have heA : A'=A := mul_left_cancel₀ (by norm_num : (-48:F) ≠ 0) h4
    subst A'
    have heB := mul_left_cancel₀ (by norm_num : (-864:F) ≠ 0) h6
    exact .inr ⟨p,q,by linear_combination heB,he⟩

end TernaryCubic

end SelmerRank
