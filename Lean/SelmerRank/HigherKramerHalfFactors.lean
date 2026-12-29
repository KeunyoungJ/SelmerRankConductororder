import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerRootHalf

/-! Recover the two square-root factors of a half, including when
the point being halved is itself a cubic root. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

theorem kramer_half_factors (r : F) (hr : shortRhs W r = 0)
    (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (P : W.toAffine.Point) (hp : 2 • P = .some x y hxy) :
    ∃ t m : F, t^2 = x^2+x*r+r^2+W.a₄ ∧ m^2 = 2*x+r+2*t := by
  by_cases he : x = r
  · subst x
    have hy := shortPoint_equation W r y hxy
    rw [hr,sq_eq_zero_iff] at hy
    subst y
    obtain ⟨u,m,_,hu,hm⟩ := kramer_half_root W r hr hxy P hp
    exact ⟨u,m,by linear_combination hu,by linear_combination hm⟩
  cases P with
  | zero =>
    change 2 • (0 : W.toAffine.Point) = _ at hp
    rw [nsmul_zero] at hp
    exact (Affine.Point.some_ne_zero _ hp.symm).elim
  | some u v huv =>
    have hv : v ≠ 0 := by
      intro e
      rw [two_nsmul,Affine.Point.add_self_of_Y_eq (by rw [shortPoint_negY,e,neg_zero])] at hp
      exact Affine.Point.some_ne_zero _ hp.symm
    obtain ⟨_,hP⟩ := shortPoint_double_formula W u v huv hv
    rw [hP] at hp
    let l := (3*u^2+W.a₄)/(2*v)
    have h₁ : l^2-2*u = x := (Affine.Point.some.inj hp).1
    have h₂ : l*(u-x)-v = y := by
      have h : l*(u-(l^2-2*u))-v = y := (Affine.Point.some.inj hp).2
      rwa [h₁] at h
    have h₃ : u ≠ r := by
      intro h
      have e := shortPoint_equation W u v huv
      rw [h,hr,sq_eq_zero_iff] at e
      exact hv e
    let s := (v+l*(r-u))/(u-r)
    let t := u-r+s*l
    have h₄ : s^2 = x-r := by
      unfold s
      rw [div_pow,div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr h₃)),mul_comm (x-r),←h₁]
      exact kramer_line_tangent _ _ _ _ _ hr (shortPoint_equation W u v huv)
        (mul_ne_zero (by norm_num) hv)
    have h₅ : s*(u-r) = v+l*(r-u) := div_mul_cancel₀ _ (sub_ne_zero.mpr h₃)
    have h₆ : s*t = -y := by
      unfold t
      linear_combination h₅ + l*h₄ - h₂
    refine ⟨t,s+l,?_,?_⟩
    · apply mul_left_cancel₀ (sub_ne_zero.mpr he)
      have h₇ := shortPoint_equation W x y hxy
      unfold shortRhs at hr h₇
      linear_combination h₇ + hr + (s*t-y)*h₆ - t^2*h₄
    · unfold t
      linear_combination h₄ + h₁

end SelmerRank.HigherRecord

