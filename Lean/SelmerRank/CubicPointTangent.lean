import SelmerRank.CubicPointCoordinates

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable [CharZero F]
namespace TernaryCubic

omit [CharZero F] in
theorem tangent_vector (f : TernaryCubic F) (y z : F) :
    2 * (f.coordinates 1*y + f.coordinates 2*z) =
      f.evalAt 1 y z + f.evalAt (-1) y z - 2*f.evalAt 0 y z := by
  simp only [evalAt_eq]
  ring

theorem tangent_normalize (f : TernaryCubic F) (h0 : f.coordinates 0 = 0)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧ (f.transform g).coordinates 0 = 0 ∧
      (f.transform g).coordinates 1 = 0 ∧ (f.transform g).coordinates 2 = -1 := by
  let a := f.coordinates 1
  let b := f.coordinates 2
  have h : ∃ u v : F, a*u + b*v = 1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hd (ternaryCubicDiscriminant_zero_first _ h0 ha hb)
      exact ⟨0,b⁻¹,by rw [mul_zero,zero_add,mul_inv_cancel₀ hb]⟩
    · exact ⟨a⁻¹,0,by rw [mul_zero,add_zero,mul_inv_cancel₀ ha]⟩
  obtain ⟨u,v,hu⟩ := h
  let g := !![(-1:F),0,0;0,b,u;0,-a,v]
  have hg : g.det = -1 := by
    simp [g,Matrix.det_fin_three]
    linear_combination -hu
  have he (x y z : F) : (f.transform g).evalAt x y z =
      -f.evalAt (-x) (b*y+u*z) (-a*y+v*z) := by
    rw [evalAt_transform,hg]
    simp [g]
  have ht (y z : F) : 2 * ((f.transform g).coordinates 1*y + (f.transform g).coordinates 2*z) =
      -(2 * (a*(b*y+u*z) + b*(-a*y+v*z))) := by
    rw [tangent_vector,he,he,he]
    unfold a b
    rw [tangent_vector]
    simp only [neg_neg,neg_zero]
    ring
  refine ⟨g,hg.trans_ne (neg_ne_zero.mpr one_ne_zero),?_,?_,?_⟩
  · have hh := he 1 0 0
    simp [evalAt_eq,h0] at hh
    exact hh
  · have hh := ht 1 0
    linear_combination hh / 2
  · have hh := ht 0 1
    linear_combination hh / 2 - hu

/-- Complete the terms linear in x by an ordinary translation. -/
def pointed (c h i j k : F) : TernaryCubic F := ofCoordinates ![0,0,-1,c,0,0,h,i,j,k]

omit [CharZero F] in
theorem pointed_eval (c h i j k x y z : F) :
    (pointed c h i j k).evalAt x y z =
      -x^2*z+c*x*y^2+h*y^3+i*y^2*z+j*y*z^2+k*z^3 := by
  simp [pointed,evalAt_ofCoordinates]

theorem pointed_normalize (f : TernaryCubic F) (h0 : f.coordinates 0 = 0)
    (h1 : f.coordinates 1 = 0) (h2 : f.coordinates 2 = -1) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      ∃ c h i j k : F, f.transform g = pointed c h i j k := by
  let a := f.coordinates
  let d := a 4 / 2
  let e := a 5 / 2
  let g := !![1,d,e;0,1,0;0,0,1]
  have hg : g.det = 1 := by simp [g,Matrix.det_fin_three]
  refine ⟨g,hg.trans_ne one_ne_zero,a 3,a 6+a 3*d,a 7+a 3*e+d^2,a 8+2*d*e,a 9+e^2,?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,evalAt_eq,pointed_eval]
  simp [g,d,e,a,h0,h1,h2]
  ring

end TernaryCubic

end SelmerRank
