import SelmerRank.HigherKramerTorsion
import SelmerRank.HigherKramerLineProduct

/-! Bounding the two-torsion and detecting a non-double
using one rational root of a short cubic. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

theorem kramer_unique_root_card (hd : W.Δ ≠ 0) (r : F) (hr : shortRhs W r = 0)
    (hD : ∀ x : F, x^2 ≠ -3*r^2-4*W.a₄) :
    Nat.card {P : W.toAffine.Point // 2 • P = 0} = 2 := by
  let S := {x : F // x^3+W.a₄*x+W.a₆ = 0}
  have hs (x : S) : x.val = r := by
    by_contra hx
    have h₁ : x.val^2+x.val*r+r^2+W.a₄ = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
      rw [mul_zero]
      have hh := x.property
      unfold shortRhs at hr
      linear_combination hh - hr
    apply hD (2*x.val+r)
    linear_combination 4*h₁
  let : Unique S := ⟨⟨⟨r,hr⟩⟩,fun x => Subtype.ext (hs x)⟩
  have hw : W = ⟨0,0,0,W.a₄,W.a₆⟩ := by
    ext1
    · exact W.a₁_of_isShortNF
    · exact W.a₂_of_isShortNF
    · exact W.a₃_of_isShortNF
    · rfl
    · rfl
  rw [hw] at hd
  simp only [two_nsmul]
  rw [hw,kramer_residue_card _ _ (by norm_num) hd]
  change Nat.card (Option S) = 2
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_unique]

theorem kramer_double_square (r : F) (hr : shortRhs W r = 0)
    (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (P : W.toAffine.Point) (hp : 2 • P = .some x y hxy) :
    ∃ z : F, z^2 = x-r := by
  cases P with
  | zero =>
    change 2 • (0 : W.toAffine.Point) = _ at hp
    rw [nsmul_zero] at hp
    exact False.elim (Affine.Point.some_ne_zero _ hp.symm)
  | some u v huv =>
    have hv : v ≠ 0 := by
      intro e
      rw [two_nsmul,Affine.Point.add_self_of_Y_eq (by rw [shortPoint_negY,e,neg_zero])] at hp
      exact Affine.Point.some_ne_zero _ hp.symm
    obtain ⟨_,he⟩ := shortPoint_double_formula W u v huv hv
    rw [he] at hp
    let m := (3*u^2+W.a₄)/(2*v)
    have h₁ : m^2-2*u = x := (Affine.Point.some.inj hp).1
    have h₂ : u ≠ r := by
      intro h'
      have hh := shortPoint_equation W u v huv
      rw [h',hr,sq_eq_zero_iff] at hh
      exact hv hh
    refine ⟨(v+m*(r-u))/(u-r),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr h₂)),mul_comm (x-r),←h₁]
    exact kramer_line_tangent W.a₄ W.a₆ r u v hr (shortPoint_equation W u v huv)
      (mul_ne_zero (by norm_num) hv)

end SelmerRank.HigherRecord

