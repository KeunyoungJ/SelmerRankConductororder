import SelmerRank.ShortFivePointData
import SelmerRank.ShortFiveRationalIdentity

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

/-- A zero of the actual degree-twelve fifth division polynomial is
a nonzero point killed by multiplication by five. -/
theorem shortPoint_five_zero_of_psi_zero (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hq : shortPsi5 W x=0) : 5 • (Affine.Point.some x y hxy)=0 := by
  obtain ⟨hg,hp,ht⟩ := shortPsi5_root_factors_nonzero W x hq
  have hy : y≠0 := by
    intro h
    rw [← shortPoint_equation W x y hxy,h] at hg
    exact hg (by simp)
  obtain ⟨huv,hwz,h2,h3,hd,hv,hs⟩ := shortFivePointData W x y hxy hy hp
  let P : W.toAffine.Point := Affine.Point.some x y hxy
  rw [hq,zero_div] at hd
  have he : (2•P).xRep=(3•P).xRep := by
    change (2 • Affine.Point.some x y hxy).xRep=(3 • Affine.Point.some x y hxy).xRep
    rw [h2,h3,Affine.Point.xRep_some,Affine.Point.xRep_some]
    exact congrArg (fun a : F=>![a,1]) (sub_eq_zero.mp hd)
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep he with h|h
  · have hP : P=0 := by
      rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul] at h
      exact add_left_cancel (h.symm.trans (add_zero (2•P)).symm)
    exact (Affine.Point.some_ne_zero hxy hP).elim
  · change 5 • P=0
    rw [show (5:ℕ)=2+3 by decide,add_nsmul,h,neg_add_cancel]

/-- The actual x-coordinate of multiplication by five away from the
fifth division polynomial. The exceptional points of order two and
three are treated within the same formula. -/
theorem shortPoint_five_xRep_formula (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hq : shortPsi5 W x≠0) :
    (5 • (Affine.Point.some x y hxy)).xRep=![shortPhi5 W x/(shortPsi5 W x)^2,1] := by
  let P : W.toAffine.Point := Affine.Point.some x y hxy
  by_cases hy : y=0
  · have hg : shortRhs W x=0 := by rw [← shortPoint_equation W x y hxy,hy]; simp
    have h5 : 5 • P=P := by
      rw [show (5:ℕ)=2*2+1 by decide,add_nsmul,mul_nsmul,show 2 • P=0 from
        shortPoint_double_zero_of_y_zero W x y hxy hy,nsmul_zero,one_nsmul,zero_add]
    have hx : shortPhi5 W x/(shortPsi5 W x)^2=x := by
      rw [shortPhi5,hg,mul_zero,zero_mul,zero_mul,zero_mul,sub_zero,mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
    change (5•P).xRep=_
    rw [h5,hx]
    rfl
  · by_cases hp : shortPsi3 W x=0
    · have h3 : 3 • P=0 := shortPoint_triple_zero_of_psi_zero W x y hxy hp
      have h5 : 5 • P= -P := by
        apply eq_neg_of_add_eq_zero_left
        calc
          _ = 6 • P := by rw [show (6:ℕ)=5+1 by decide,add_nsmul,one_nsmul]
          _ = _ := by rw [show (6:ℕ)=3*2 by decide,mul_nsmul,h3,nsmul_zero]
      have hx : shortPhi5 W x/(shortPsi5 W x)^2=x := by
        rw [shortPhi5,hp,mul_zero,zero_mul,sub_zero,mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
      change (5•P).xRep=_
      rw [h5,Affine.Point.xRep_neg,hx]
      rfl
    · let l := shortTangentNumerator W x/(2*y)
      let u := l^2-2*x
      let v := l*(x-u)-y
      let s := (v-y)/(u-x)
      let w := s^2-u-x
      let z := s*(u-w)-v
      obtain ⟨huv,hwz,h2,h3,hd,hv,hs⟩ := shortFivePointData W x y hxy hy hp
      change W.toAffine.Nonsingular u v at huv
      change W.toAffine.Nonsingular w z at hwz
      change 2 • Affine.Point.some x y hxy=Affine.Point.some u v huv at h2
      change 3 • Affine.Point.some x y hxy=Affine.Point.some w z hwz at h3
      change u-w=shortPsi5 W x/(4*shortRhs W x*(shortPsi3 W x)^2) at hd
      change v=shortPsi4Factor W x/(8*y*shortRhs W x) at hv
      change s= -l+8*y*shortRhs W x/shortPsi3 W x at hs
      have hg : shortRhs W x≠0 := by rw [← shortPoint_equation W x y hxy]; exact pow_ne_zero _ hy
      have huw : u≠w := sub_ne_zero.mp (by
        rw [hd]
        exact div_ne_zero hq (mul_ne_zero (mul_ne_zero (by norm_num) hg) (pow_ne_zero _ hp)))
      let r := shortPsi4Factor W x*(shortPsi3 W x)^2/(y*shortPsi5 W x)
      let L := (v-z)/(u-w)
      have hL : L= -s+r := by
        have hz : v-z= -s*(u-w)+2*v := by dsimp only [z]; ring
        rw [show L=(v-z)/(u-w) from rfl,hz,hd,hv]
        dsimp only [r]
        field_simp [hy,hg,hp,hq]
        ring
      have hx : L^2-u-w=shortPhi5 W x/(shortPsi5 W x)^2 := by
        calc
          _ = x-2*s*r+r^2 := by rw [hL]; dsimp only [w]; ring
          _ = _ := by
            rw [hs]
            dsimp only [l,r,shortPhi5]
            simpa only [neg_div] using shortFiveRationalIdentity x y (shortRhs W x) (shortTangentNumerator W x)
              (shortPsi3 W x) (shortPsi4Factor W x) (shortPsi5 W x) hy hp hq
              (shortPoint_equation W x y hxy) rfl rfl
      obtain ⟨h5,hadd⟩ := shortPoint_add_formula W u v w z huv hwz huw
      change (5 • Affine.Point.some x y hxy).xRep=_
      rw [show (5:ℕ)=2+3 by decide,add_nsmul,h2,h3,hadd,Affine.Point.xRep_some]
      change ![L^2-u-w,1]=_
      rw [hx]

theorem shortPoint_five_zero_iff (x y : F) (hxy : W.toAffine.Nonsingular x y) :
    5 • Affine.Point.some x y hxy=0 ↔ shortPsi5 W x=0 := by
  refine ⟨?_,shortPoint_five_zero_of_psi_zero W x y hxy⟩
  intro h
  by_contra hq
  have he := shortPoint_five_xRep_formula W x y hxy hq
  rw [h,Affine.Point.xRep_zero] at he
  exact zero_ne_one (congrFun he 1)

end SelmerRank
