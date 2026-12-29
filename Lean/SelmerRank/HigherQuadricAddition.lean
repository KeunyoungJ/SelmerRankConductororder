import SelmerRank.HigherQuadricTranslation
import SelmerRank.ShortPointCoordinates

/-! The affine formulas used for the degree-four addition law.
The coordinates are shifted to the doubled point of the translation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
theorem shifted_point (u x y : F) :
    shiftQuadric u *ᵥ ![1,x,y,x^2] = ![1,x-u,y,(x-u)^2] := by
  funext i
  fin_cases i <;> simp [shiftQuadric,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  all_goals ring

omit [CharZero F] in
theorem shifted_infinity (u : F) :
    shiftQuadric u *ᵥ ![0,0,0,1] = ![0,0,0,1] := by
  funext i
  fin_cases i <;> simp [shiftQuadric,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

omit [CharZero F] in
theorem shifted_equation (A B u x y : F) (h : y^2 = x^3+A*x+B) (hu : u^3+A*u+B=0) :
    y^2 = (x-u)^3 + 3*u*(x-u)^2 + (3*u^2+A)*(x-u) := by
  linear_combination h + hu

omit [CharZero F] in
theorem shifted_two_add (x y D E : F) (hx : x ≠ 0) (hy : y^2 = x^3+E*x^2+D*x) :
    let s := y / x
    let z := s^2-x-E
    let w := -s*z
    twoMatrix D *ᵥ ![1,x,y,x^2] = x^2 • ![1,z,w,z^2] := by
  dsimp only
  have hz : (y/x)^2 - x - E = D / x := by
    field_simp
    linear_combination hy
  rw [hz]
  funext i
  fin_cases i <;> simp [twoMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> field_simp

omit [CharZero F] in
theorem shifted_four_data (A B p q m u : F) (hp : q^2 = p^3+A*p+B)
    (hu : u^3+A*u+B=0) (hq : q ≠ 0) (hs : m^2 = u+2*p)
    (ht : m*(p-u) = q) :
    p-u ≠ 0 ∧ m ≠ 0 ∧ (p-u)^2 = 3*u^2+A ∧ m^2-2*(p-u) = 3*u := by
  have h := mul_ne_zero_iff.mp (ht.trans_ne hq)
  refine ⟨h.2,h.1,?_,by rw [hs]; ring⟩
  apply mul_right_cancel₀ h.2
  have eq := shifted_equation A B u p q hp hu
  rw [←ht,mul_pow,hs] at eq
  linear_combination eq

omit [CharZero F] in
theorem shifted_four_add (r m x y : F) (hx : x ≠ r)
    (hy : y^2 = x*(x-r)^2 + m^2*x^2) :
    let s := (y-m*r)/(x-r)
    let z := s^2-x-r-(m^2-2*r)
    let w := s*(r-z)-m*r
    let h := (x-r)^2+2*m*(y+m*x)
    fourMatrix r m *ᵥ ![1,x,y,x^2] = h • ![1,z,w,z^2] := by
  dsimp only
  let S := (x-r)^2
  let L := y+m*x
  let J := y-m*x
  let h := S + 2*m*L
  let s := (y-m*r)/(x-r)
  let z := s^2-x-r-(m^2-2*r)
  have e : S*z = r*(S-2*m*J) := by
    dsimp only [S,z,s,J]
    field_simp [sub_ne_zero.mpr hx]
    linear_combination hy
  have e₁ : h*(S-2*m*J) = S^2 := by
    dsimp only [h,S,L,J]
    linear_combination -4*m^2*hy
  have e₂ : h*z = r*S := by
    apply mul_left_cancel₀ (show S ≠ 0 from pow_ne_zero _ (sub_ne_zero.mpr hx))
    rw [←mul_assoc,mul_comm S h,mul_assoc,e,mul_left_comm h r,e₁]
    ring
  have e₃ : s*L = x*(x-r)+m*L := by
    dsimp only [s,L]
    field_simp [sub_ne_zero.mpr hx]
    linear_combination hy
  have e₄ : h*(s*(r-z)-m*r) = m*r*(x^2-r^2) := by
    rw [mul_sub,mul_left_comm h s,mul_sub h r z,e₂]
    dsimp only [h,S]
    linear_combination 2*m*r*e₃
  change fourMatrix r m *ᵥ _ = h • ![1,z,s*(r-z)-m*r,z^2]
  funext i
  fin_cases i <;> simp [fourMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  · dsimp only [h,S,L]; ring
  · rw [e₂]; dsimp only [S]; ring
  · rw [e₄]; ring
  · rw [sq z,←mul_assoc h z z,e₂,mul_assoc r S z,e]
    dsimp only [S,J]
    ring

end SelmerRank.HigherSiegel
