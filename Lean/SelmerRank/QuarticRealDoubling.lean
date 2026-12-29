import SelmerRank.QuarticGeneralKummerMass
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank.QuarticPoint

variable (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]

theorem shortRhs_nonsingular_iff (x y : ℝ) :
    W.toAffine.Nonsingular x y ↔ y^2 = shortRhs W x := by
  constructor
  · exact shortPoint_equation W x y
  · intro h
    apply Affine.equation_iff_nonsingular.mp
    apply (Affine.equation_iff _ _).mpr
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using h

omit [W.IsElliptic] in
theorem shortPoint_double_above_root (r : ℝ) (hr : shortRhs W r = 0)
    (u v : ℝ) (huv : W.toAffine.Nonsingular u v) (hv : v≠0) :
    4*v^2*((shortTangentNumerator W u/(2*v))^2-2*u-r) =
      ((u-r)^2-shortTangentNumerator W r)^2 := by
  have he := shortPoint_equation W u v huv
  have h : 4*v^2*(shortTangentNumerator W u/(2*v))^2 = shortTangentNumerator W u ^ 2 := by
    rw [div_pow,show 4*v^2=(2*v)^2 by ring,mul_div_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (by norm_num) hv))]
  rw [mul_sub,mul_sub,h,he]
  unfold shortTangentNumerator shortRhs
  unfold shortRhs at hr
  linear_combination (-8*u-4*r)*hr

omit [W.IsElliptic] in
theorem real_double_x_ge_root (r : ℝ) (hr : shortRhs W r = 0)
    (x y : ℝ) (h : W.toAffine.Nonsingular x y)
    (hd : Affine.Point.some x y h ∈ (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range) :
    r ≤ x := by
  obtain ⟨Q,hQ⟩ := hd
  change 2 • Q = Affine.Point.some x y h at hQ
  have hn : 2 • Q ≠ 0 := by rw [hQ]; exact Affine.Point.some_ne_zero _
  cases Q with
  | zero => exact (hn (nsmul_zero 2)).elim
  | some u v huv =>
    have hv := some_y_ne_zero_of_double_ne_zero W huv hn
    obtain ⟨_,he⟩ := shortPoint_double_formula W u v huv hv
    have hx := (Affine.Point.some.inj (he.symm.trans hQ)).1
    have hl := shortPoint_double_above_root W r hr u v huv hv
    rw [hx] at hl
    have hp : 0 < 4*v^2 := by positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hl.trans_ge (sq_nonneg _)) hp)

/-- On the unbounded branch, the duplication formula has a preimage by
the intermediate value theorem between the largest root and its shift
by the square root of the derivative. -/
theorem real_double_of_ge_root (r : ℝ) (hr : shortRhs W r = 0)
    (hd : 0 < shortTangentNumerator W r) (hp : ∀ u : ℝ, r < u → 0 < shortRhs W u)
    (x y : ℝ) (h : W.toAffine.Nonsingular x y) (hx : r ≤ x) :
    Affine.Point.some x y h ∈ (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range := by
  let D := shortTangentNumerator W r
  let t := r + Real.sqrt D
  let g (u : ℝ) := ((u-r)^2-D)^2 - 4*shortRhs W u*(x-r)
  have hrt : r < t := lt_add_of_pos_right r (Real.sqrt_pos.2 hd)
  have hg : 0 < g r := by
    simp only [g,sub_self,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_sq,hr,mul_zero,zero_mul,
      sub_zero]
    exact pow_pos hd _
  have hgt : g t ≤ 0 := by
    have he : (t-r)^2 = D := by rw [show t = _ from rfl,add_sub_cancel_left,Real.sq_sqrt hd.le]
    simp only [g,he,sub_self,zero_pow (by decide : 2≠0),zero_sub,neg_nonpos]
    exact mul_nonneg (mul_nonneg (by norm_num) (hp t hrt).le) (sub_nonneg.mpr hx)
  have hgc : Continuous g := by unfold g shortRhs; fun_prop
  obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc' hrt.le hgc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g t) (g r) from ⟨hgt,hg.le⟩)
  have hru : r < u := lt_of_le_of_ne hu.1 (by intro he; rw [←he] at hgu; exact hg.ne' hgu)
  let v := Real.sqrt (shortRhs W u)
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr (hp u hru)).ne'
  have hv' : v^2 = shortRhs W u := Real.sq_sqrt (hp u hru).le
  have huv := (shortRhs_nonsingular_iff W u v).mpr hv'
  obtain ⟨hz,he⟩ := shortPoint_double_formula W u v huv hv
  have hx' : (shortTangentNumerator W u/(2*v))^2-2*u = x := by
    apply (sub_left_inj (a := r)).mp
    apply mul_left_cancel₀ (show 4*v^2 ≠ 0 by positivity)
    rw [shortPoint_double_above_root W r hr u v huv hv,hv']
    exact sub_eq_zero.mp hgu
  let z := shortTangentNumerator W u/(2*v) *
    (u-((shortTangentNumerator W u/(2*v))^2-2*u))-v
  have hzz : z^2 = y^2 := by
    rw [shortPoint_equation W x y h,←hx']
    exact shortPoint_equation W _ _ hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzz with hzy|hzy
  · refine ⟨Affine.Point.some u v huv,?_⟩
    exact he.trans (Affine.Point.some.injEq .. |>.mpr ⟨hx',hzy⟩)
  · refine ⟨-(Affine.Point.some u v huv),?_⟩
    rw [map_neg]
    change -(2 • (Affine.Point.some u v huv)) = _
    rw [he,Affine.Point.neg_some]
    apply Affine.Point.some.injEq .. |>.mpr
    exact ⟨hx',by rw [shortPoint_negY]; change -z = y; rw [hzy,neg_neg]⟩

end SelmerRank.QuarticPoint
