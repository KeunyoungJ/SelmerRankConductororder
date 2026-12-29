import SelmerRank.ShortDivisionDegrees
import SelmerRank.ShortPointCoordinates

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

omit [CharZero F] [W.IsElliptic] in
theorem shortPoint_double_zero_of_y_zero (x y : F) (hxy : W.toAffine.Nonsingular x y) (hy : y=0) :
    2 • (Affine.Point.some x y hxy)=0 := by
  rw [two_nsmul]
  apply Affine.Point.add_self_of_Y_eq
  rw [shortPoint_negY,hy,neg_zero]

theorem shortPoint_triple_zero_of_psi_zero (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hψ : shortPsi3 W x=0) : 3 • (Affine.Point.some x y hxy)=0 := by
  have hg := shortPsi3_zero_rhs_ne_zero W x hψ
  have hy : y≠0 := by
    intro h
    rw [← shortPoint_equation W x y hxy,h] at hg
    exact hg (by simp)
  let P : W.toAffine.Point := Affine.Point.some x y hxy
  obtain ⟨h2,hQ⟩ := shortPoint_double_formula W x y hxy hy
  have hd := shortPoint_double_xdiff W x y hxy hy
  dsimp only at hd
  rw [hψ,neg_zero,zero_div] at hd
  have hX : (2 • P).xRep=P.xRep := by
    change (2 • Affine.Point.some x y hxy).xRep=(Affine.Point.some x y hxy).xRep
    rw [hQ,Affine.Point.xRep_some,Affine.Point.xRep_some,sub_eq_zero.mp hd]
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hX with h|h
  · have hP : P=0 := by
      rw [two_nsmul] at h
      exact add_right_cancel (h.trans (zero_add P).symm)
    exact (Affine.Point.some_ne_zero hxy hP).elim
  · change 3 • P=0
    rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul,h,neg_add_cancel]

omit [W.IsElliptic] in
/-- The affine coordinate formula for multiplication by three, on
the complement of its division polynomial. -/
theorem shortPoint_triple_formula (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hψ : shortPsi3 W x≠0) :
    ∃ (z : F) (h' : W.toAffine.Nonsingular (shortPhi3 W x/(shortPsi3 W x)^2) z),
      3 • (Affine.Point.some x y hxy)=Affine.Point.some _ z h' := by
  by_cases hy : y=0
  · have hg : shortRhs W x=0 := by rw [← shortPoint_equation W x y hxy,hy]; simp
    have hX : shortPhi3 W x/(shortPsi3 W x)^2=x := by
      unfold shortPhi3
      rw [hg,mul_zero,zero_mul,sub_zero,mul_div_cancel_right₀ _ (pow_ne_zero _ hψ)]
    have h' : W.toAffine.Nonsingular (shortPhi3 W x/(shortPsi3 W x)^2) y := by rwa [hX]
    refine ⟨y,h',?_⟩
    rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul,shortPoint_double_zero_of_y_zero W x y hxy hy,zero_add]
    exact Affine.Point.some.injEq .. |>.mpr ⟨hX.symm,rfl⟩
  · let l := shortTangentNumerator W x/(2*y)
    let u := l^2-2*x
    let v := l*(x-u)-y
    obtain ⟨huv,h2⟩ := shortPoint_double_formula W x y hxy hy
    change W.toAffine.Nonsingular u v at huv
    change 2 • Affine.Point.some x y hxy=Affine.Point.some u v huv at h2
    have hd : u-x= -shortPsi3 W x/(4*shortRhs W x) := shortPoint_double_xdiff W x y hxy hy
    have hg : shortRhs W x≠0 := by rw [← shortPoint_equation W x y hxy]; exact pow_ne_zero _ hy
    have hux : u≠x := sub_ne_zero.mp (by rw [hd]; exact div_ne_zero (neg_ne_zero.mpr hψ) (mul_ne_zero (by norm_num) hg))
    let s := (v-y)/(u-x)
    have hs : s= -l+8*y*shortRhs W x/shortPsi3 W x := by
      have hv : v-y= -l*(u-x)-2*y := by dsimp [v]; ring
      rw [show s=(v-y)/(u-x) from rfl,hv,hd]
      field_simp [hψ,hg]
      ring
    have hx3 : s^2-u-x=shortPhi3 W x/(shortPsi3 W x)^2 := by
      rw [hs]
      dsimp only [u,l]
      unfold shortPhi3 shortPsi4Factor
      rw [← shortPoint_equation W x y hxy]
      field_simp [hy,hψ]
      ring
    obtain ⟨h3,hadd⟩ := shortPoint_add_formula W u v x y huv hxy hux
    change W.toAffine.Nonsingular (s^2-u-x) (s*(u-(s^2-u-x))-v) at h3
    let z := s*(u-(s^2-u-x))-v
    have h' : W.toAffine.Nonsingular (shortPhi3 W x/(shortPsi3 W x)^2) z := by
      rw [← hx3]
      exact h3
    refine ⟨z,h',?_⟩
    rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul,h2,hadd]
    exact Affine.Point.some.injEq .. |>.mpr ⟨hx3,rfl⟩

theorem shortPoint_triple_zero_iff (x y : F) (hxy : W.toAffine.Nonsingular x y) :
    3 • (Affine.Point.some x y hxy)=0 ↔ shortPsi3 W x=0 := by
  refine ⟨?_,shortPoint_triple_zero_of_psi_zero W x y hxy⟩
  intro h
  by_contra hψ
  obtain ⟨z,hz,he⟩ := shortPoint_triple_formula W x y hxy hψ
  rw [he] at h
  exact Affine.Point.some_ne_zero hz h

end SelmerRank
