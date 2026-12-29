import SelmerRank.CubicPointTangent

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
namespace TernaryCubic

/-- The point (p,q) on Y²=X³+A X+B gives the degree-three model
obtained by using the slope (Y+q)/(X-p) as a coordinate. -/
def slopeModel (A p q : F) : TernaryCubic F :=
  ofCoordinates ![0,0,-1,1,0,-p,0,-p,-2*q,-(p^2+A)]

theorem slopeModel_eval (A p q x y z : F) :
    (slopeModel A p q).evalAt x y z =
      (x-p*z)*y^2 - 2*q*y*z^2 - x^2*z - p*x*z^2 - (p^2+A)*z^3 := by
  simp [slopeModel,evalAt_ofCoordinates]
  ring

theorem slopeModel_invariants (A p q : F) :
    ternaryCubic_c4 (slopeModel A p q).coordinates = -48*A ∧
      ternaryCubic_c6 (slopeModel A p q).coordinates = -864*(q^2-p^3-A*p) := by
  rw [slopeModel,coordinates_ofCoordinates]
  simp [ternaryCubic_c4,ternaryCubic_c6]
  constructor <;> ring

variable [CharZero F]

theorem flex_normalize (h i j k : F) (hh : h ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      ∃ A B : F, (pointed 0 h i j k).transform g = ofCoordinates (ternaryCubicWeierstrass A B) := by
  let g := !![0,h⁻¹,0;h⁻¹,0,-i/(3*h);0,0,1]
  have hg : g.det = -(h⁻¹^2) := by simp [g,Matrix.det_fin_three]; ring
  refine ⟨g,hg.trans_ne (by exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hh))),
    h*j-i^2/3,h^2*k-h*j*i/3+2*i^3/27,?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,pointed_eval,evalAt_ofCoordinates]
  simp [g,ternaryCubicWeierstrass]
  field_simp
  ring

theorem slope_rescale (c h i j k : F) (hc : c ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      (pointed c h i j k).transform g = pointed 1 (h/c) i (c*j) (c^2*k) := by
  let g := !![c⁻¹,0,0;0,c⁻¹,0;0,0,1]
  have hg : g.det = c⁻¹^2 := by simp [g,Matrix.det_fin_three,pow_two]
  refine ⟨g,hg.trans_ne (pow_ne_zero _ (inv_ne_zero hc)),?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,pointed_eval,pointed_eval]
  simp [g]
  field_simp

theorem slope_normalize (h i j k : F) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      ∃ A p q : F, (pointed 1 h i j k).transform g = slopeModel A p q := by
  let b := h^2-i/3
  let p := h^2-2*i/3
  let q := -h^3+i*h-j/2
  let A := -(b*h^2-b^2-h^4+i*h^2-j*h+k)-p^2
  let g := !![1,-h,b;0,1,-h;0,0,1]
  have hg : g.det = 1 := by simp [g,Matrix.det_fin_three]
  refine ⟨g,hg.trans_ne one_ne_zero,A,p,q,?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,pointed_eval,slopeModel_eval]
  simp [g,A,q,p,b]
  ring

end TernaryCubic

end SelmerRank
