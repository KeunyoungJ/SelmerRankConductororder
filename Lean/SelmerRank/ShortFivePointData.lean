import SelmerRank.ShortTripling
import SelmerRank.ShortFiveDivisionPolynomials

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

omit [W.IsElliptic] in
/-- Coordinates of the double and triple needed for the secant computing
multiplication by five. The difference of their x-coordinates is the
fifth division polynomial divided by the third and second denominators. -/
theorem shortFivePointData (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hy : y≠0) (hp : shortPsi3 W x≠0) :
    let l := shortTangentNumerator W x/(2*y)
    let u := l^2-2*x
    let v := l*(x-u)-y
    let s := (v-y)/(u-x)
    let w := s^2-u-x
    let z := s*(u-w)-v
    ∃ (huv : W.toAffine.Nonsingular u v) (hwz : W.toAffine.Nonsingular w z),
      2 • (Affine.Point.some x y hxy)=Affine.Point.some u v huv ∧
      3 • (Affine.Point.some x y hxy)=Affine.Point.some w z hwz ∧
      u-w=shortPsi5 W x/(4*shortRhs W x*(shortPsi3 W x)^2) ∧
      v=shortPsi4Factor W x/(8*y*shortRhs W x) ∧
      s= -l+8*y*shortRhs W x/shortPsi3 W x := by
  dsimp only
  let l := shortTangentNumerator W x/(2*y)
  let u := l^2-2*x
  let v := l*(x-u)-y
  have hy2 := shortPoint_equation W x y hxy
  have hg : shortRhs W x≠0 := by rw [← hy2]; exact pow_ne_zero _ hy
  obtain ⟨huv,h2⟩ := shortPoint_double_formula W x y hxy hy
  change W.toAffine.Nonsingular u v at huv
  change 2 • Affine.Point.some x y hxy=Affine.Point.some u v huv at h2
  have hd : u-x= -shortPsi3 W x/(4*shortRhs W x) := shortPoint_double_xdiff W x y hxy hy
  have hux : u≠x := sub_ne_zero.mp (by rw [hd]; exact div_ne_zero (neg_ne_zero.mpr hp) (mul_ne_zero (by norm_num) hg))
  let s := (v-y)/(u-x)
  let w := s^2-u-x
  let z := s*(u-w)-v
  obtain ⟨hwz,hadd⟩ := shortPoint_add_formula W u v x y huv hxy hux
  change W.toAffine.Nonsingular w z at hwz
  have h3 : 3 • Affine.Point.some x y hxy=Affine.Point.some w z hwz := by
    rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul,h2,hadd]
  have hw : w=shortPhi3 W x/(shortPsi3 W x)^2 := by
    obtain ⟨r,hr,he⟩ := shortPoint_triple_formula W x y hxy hp
    exact (Affine.Point.some.injEq .. |>.mp (h3.symm.trans he)).1
  refine ⟨huv,hwz,h2,h3,?_,?_,?_⟩
  · change u-w=_
    have hu : u=x-shortPsi3 W x/(4*shortRhs W x) := by linear_combination hd
    rw [hu,hw,shortPhi3,shortPsi5]
    field_simp [hp,hg]
    ring
  · change v=_
    have hu : x-u=shortPsi3 W x/(4*shortRhs W x) := by linear_combination -hd
    dsimp only [v,l]
    rw [hu,shortPsi4Factor,← hy2]
    field_simp [hy]
    ring
  · change s=_
    have hv : v-y= -l*(u-x)-2*y := by dsimp [v]; ring
    rw [show s=(v-y)/(u-x) from rfl,hv,hd]
    dsimp only [l]
    field_simp [hp,hg]
    ring

end SelmerRank
