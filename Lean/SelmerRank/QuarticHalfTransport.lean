import SelmerRank.QuarticTrivialStabilizer
import SelmerRank.ShortPointCoordinates

/-! Explicit transporter for a half of a nonidentity point.
The comparison uses the affine group law. Restriction to the chosen
algebraic closure at a place is a separate integration step. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix

namespace SelmerRank.QuarticHalf
variable {F : Type} [Field F] [CharZero F]

def transporter (u v s : F) : Matrix (Fin 2) (Fin 2) F :=
  !![-s,s*u-2*v;1,-u]

omit [CharZero F] in
theorem det (u v s : F) : (transporter u v s).det = 2*v := by
  simp [transporter,Matrix.det_fin_two_of]

theorem half (A B u v s : F) (hv : v ≠ 0) (h : v^2 = u^3+A*u+B)
    (hs : 2*v*s = 3*u^2+A) :
    (pointQuartic A (s^2-2*u) (s*(u-(s^2-2*u))-v)).transform (transporter u v s) =
      trivialQuartic A B := by
  have hA : A = 2*v*s-3*u^2 := by linear_combination -hs
  have hB : B = v^2-u^3-A*u := by linear_combination -h
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [BinaryQuartic.transform_eval,det]
  have he : (pointQuartic A (s^2-2*u) (s*(u-(s^2-2*u))-v)).eval
      (-s*x+(s*u-2*v)*y) (1*x+(-u)*y) = (2*v)^2*(trivialQuartic A B).eval x y := by
    rw [hB,hA]
    simp only [pointQuartic,trivialQuartic,BinaryQuartic.eval]
    ring
  have hn : 2*v ≠ 0 := mul_ne_zero (by norm_num) hv
  change (2*v)⁻¹^2 * ((pointQuartic A (s^2-2*u) (s*(u-(s^2-2*u))-v)).eval
    (-s*x+(s*u-2*v)*y) (1*x+(-u)*y)) = _
  rw [he,←mul_assoc,←mul_pow,inv_mul_cancel₀ hn,one_pow,one_mul]

omit [CharZero F] in
theorem translate (A r u v s : F) (hd : u-r ≠ 0) :
    transporter u v s * quarticRootTranslation A r =
      (r-u) • transporter (r+(3*r^2+A)/(u-r)) (-(3*r^2+A)*v/(u-r)^2)
        (s-2*v/(u-r)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transporter,quarticRootTranslation,Matrix.mul_apply,Fin.sum_univ_two] <;>
    (try field_simp) <;> ring

omit [CharZero F] in
theorem slope (A B r u v s : F) (hd : u-r ≠ 0) (hr : r^3+A*r+B = 0)
    (h : v^2 = u^3+A*u+B) (hs : 2*v*s = 3*u^2+A) :
    2 * (-(3*r^2+A)*v/(u-r)^2) * (s-2*v/(u-r)) =
      3*(r+(3*r^2+A)/(u-r))^2+A := by
  field_simp
  linear_combination (3*r^2+A) * (4*h + 4*hr - (u-r)*hs)

theorem normalForm (f : BinaryQuartic F) (x y w : F) (hxy : x ≠ 0 ∨ y ≠ 0)
    (hw : w ≠ 0) (he : w^2 = f.eval x y) :
    ∃ (g : Matrix (Fin 2) (Fin 2) F) (a b : F), g.det = w ∧
      b^2 = a^3+f.normalizedA*a+f.normalizedB ∧
      f.transform g = pointQuartic f.normalizedA a b := by
  have hm : ∃ g : Matrix (Fin 2) (Fin 2) F, g.det = w ∧ g 0 0 = x ∧ g 1 0 = y := by
    rcases hxy with hx | hy
    · refine ⟨!![x,0;y,w/x],?_,rfl,rfl⟩
      simp [Matrix.det_fin_two_of]
      field_simp
    · refine ⟨!![x,-w/y;y,0],?_,rfl,rfl⟩
      simp [Matrix.det_fin_two_of,hy]
  obtain ⟨g,hg,hx,hy⟩ := hm
  let h := f.transform g
  have h0 : h.a₀ = 1 := by
    have t := f.transform_eval g 1 0
    rw [mul_one,mul_zero,add_zero,mul_one,mul_zero,add_zero,hx,hy,← he,hg,←mul_pow,
      inv_mul_cancel₀ hw,one_pow] at t
    simpa [h,BinaryQuartic.eval] using t
  let u := -h.a₁/4
  let l : Matrix (Fin 2) (Fin 2) F := !![1,u;0,1]
  have hl : l.det = 1 := by simp [l,Matrix.det_fin_two_of]
  let t := h.transform l
  have ht : f.transform (g*l) = t := (f.transform_mul g l).symm
  have hd : (g*l).det = w := by rw [Matrix.det_mul,hg,hl,mul_one]
  have ht0 : t.a₀ = 1 := by
    unfold t BinaryQuartic.transform BinaryQuartic.substitute BinaryQuartic.scaleCoeffs
    rw [hl]
    simp [l,h0]
  have ht1 : t.a₁ = 0 := by
    unfold t BinaryQuartic.transform BinaryQuartic.substitute BinaryQuartic.scaleCoeffs
    rw [hl]
    simp [l,h0,u]
    ring
  have hn := f.normalized_transform (g*l) (hd.trans_ne hw)
  rw [ht] at hn
  refine ⟨g*l,-t.a₂/6,t.a₃/8,hd,?_,?_⟩
  · rw [←hn.1,←hn.2.1]
    unfold BinaryQuartic.normalizedA BinaryQuartic.normalizedB BinaryQuartic.I BinaryQuartic.J
    rw [ht0,ht1]
    ring
  · rw [ht,←hn.1]
    apply BinaryQuartic.eq_of_eval_eq
    intro X Y
    simp only [pointQuartic,BinaryQuartic.eval,BinaryQuartic.normalizedA,BinaryQuartic.I,ht0,ht1]
    ring

open WeierstrassCurve
open scoped Classical
variable (W : WeierstrassCurve F) [W.IsShortNF]

def pointMatrix (u v : F) : Matrix (Fin 2) (Fin 2) F :=
  transporter u v (shortTangentNumerator W u / (2*v))

theorem double_transport {u v a b : F} (hq : W.toAffine.Nonsingular u v)
    (hp : W.toAffine.Nonsingular a b) (hv : v ≠ 0)
    (h : 2 • (Affine.Point.some u v hq) = Affine.Point.some a b hp) :
    (pointQuartic W.a₄ a b).transform (pointMatrix W u v) = trivialQuartic W.a₄ W.a₆ := by
  obtain ⟨_,he⟩ := shortPoint_double_formula W u v hq hv
  rw [he,Affine.Point.some.injEq] at h
  rw [←h.1,←h.2]
  apply half _ _ _ _ _ hv (shortPoint_equation W u v hq)
  unfold shortTangentNumerator
  field_simp

/-- The nonidentity branch of the comparison for a specified Galois difference.
The scalar is nonzero, so this is an equality in PGL after projection. -/
theorem galois_translate (σ : F →+* F) (hA : σ W.a₄ = W.a₄)
    {u v r : F} (hq : W.toAffine.Nonsingular u v)
    (hq' : W.toAffine.Nonsingular (σ u) (σ v)) (hr : W.toAffine.Nonsingular r 0)
    (hv : v ≠ 0) (h : Affine.Point.some (σ u) (σ v) hq' - Affine.Point.some u v hq =
      Affine.Point.some r 0 hr) :
    r-u ≠ 0 ∧ pointMatrix W u v * quarticRootTranslation W.a₄ r =
      (r-u) • (pointMatrix W u v).map σ := by
  have eq : v^2 = u^3+W.a₄*u+W.a₆ := shortPoint_equation W u v hq
  have er : r^3+W.a₄*r+W.a₆ = 0 := by
    simpa [shortRhs] using (shortPoint_equation W r 0 hr).symm
  have hu : u ≠ r := by
    rintro rfl
    exact (pow_ne_zero 2 hv) (eq.trans er)
  have hd := sub_ne_zero.mpr hu
  obtain ⟨_,hs⟩ := shortPoint_add_formula W u v r 0 hq hr hu
  rw [add_comm,←sub_eq_iff_eq_add.mp h,Affine.Point.some.injEq] at hs
  rw [sub_zero] at hs
  have hx : (v/(u-r))^2-u-r = r+(3*r^2+W.a₄)/(u-r) := by
    field_simp
    linear_combination eq + er
  have hx' := hs.1.trans hx
  have hy : σ v = -(3*r^2+W.a₄)*v/(u-r)^2 := by
    rw [hs.2,hx]
    field_simp
    ring
  let s := shortTangentNumerator W u / (2*v)
  have ht : 2*v*s = 3*u^2+W.a₄ := by
    unfold s shortTangentNumerator
    field_simp
  have hs' : σ s = s-2*v/(u-r) := by
    apply mul_left_cancel₀ (show 2*σ v ≠ 0 by
      exact mul_ne_zero (by norm_num) ((map_ne_zero_iff σ σ.injective).mpr hv))
    have hm := congrArg σ ht
    simp only [map_mul,map_add,map_pow,map_ofNat,hA] at hm
    rw [hm,hx',hy]
    exact (slope W.a₄ W.a₆ r u v s hd er eq ht).symm
  refine ⟨sub_ne_zero.mpr hu.symm,?_⟩
  change transporter u v s * _ = (r-u) • (transporter u v s).map σ
  rw [translate _ _ _ _ _ hd]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transporter,hx',hy,hs',map_ofNat]


theorem pointMatrix_add_torsion
    {u v r u' v' : F} (hq : W.toAffine.Nonsingular u v)
    (hq' : W.toAffine.Nonsingular u' v') (hr : W.toAffine.Nonsingular r 0)
    (hv : v ≠ 0) (hv' : v' ≠ 0) (h : Affine.Point.some u' v' hq' - Affine.Point.some u v hq =
      Affine.Point.some r 0 hr) :
    r-u ≠ 0 ∧ pointMatrix W u v * quarticRootTranslation W.a₄ r =
      (r-u) • pointMatrix W u' v' := by
  have eq : v^2 = u^3+W.a₄*u+W.a₆ := shortPoint_equation W u v hq
  have er : r^3+W.a₄*r+W.a₆ = 0 := by
    simpa [shortRhs] using (shortPoint_equation W r 0 hr).symm
  have hu : u ≠ r := by
    rintro rfl
    exact (pow_ne_zero 2 hv) (eq.trans er)
  have hd := sub_ne_zero.mpr hu
  obtain ⟨_,hs⟩ := shortPoint_add_formula W u v r 0 hq hr hu
  rw [add_comm,←sub_eq_iff_eq_add.mp h,Affine.Point.some.injEq] at hs
  rw [sub_zero] at hs
  have hx : (v/(u-r))^2-u-r = r+(3*r^2+W.a₄)/(u-r) := by
    field_simp
    linear_combination eq + er
  have hx' := hs.1.trans hx
  have hy : v' = -(3*r^2+W.a₄)*v/(u-r)^2 := by
    rw [hs.2,hx]
    field_simp
    ring
  let s := shortTangentNumerator W u / (2*v)
  have ht : 2*v*s = 3*u^2+W.a₄ := by
    unfold s shortTangentNumerator
    field_simp
  have hs' : shortTangentNumerator W u' / (2*v') = s-2*v/(u-r) := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hv')).mpr
    unfold shortTangentNumerator
    rw [hx',hy]
    linear_combination - (slope W.a₄ W.a₆ r u v s hd er eq ht)
  refine ⟨sub_ne_zero.mpr hu.symm,?_⟩
  unfold pointMatrix
  change transporter u v s * _ = (r-u) • transporter u' v' (shortTangentNumerator W u' / (2*v'))
  rw [translate _ _ _ _ _ hd,hs',hx',hy]


end SelmerRank.QuarticHalf
