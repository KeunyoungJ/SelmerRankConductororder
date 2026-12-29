import SelmerRank.HigherPfaffianTatePoint
import SelmerRank.HigherPfaffianTateData
import SelmerRank.HigherPfaffianMove

/-! Projective action on the degree-five short section, in the
original affine coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix WeierstrassCurve MulAction
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

omit [W.IsShortNF] in
theorem tate_motion (p q m u t : F) (hu : u ≠ 0) (a : Kernel F)
    (ha : a.val.2.val = (-t^6)⁻¹ • (tateShift p q m u * tateSpan t * (tateShift p q m u)⁻¹))
    (P Q : W.toAffine.Point) (x y : Fin 5 → F) (c : F)
    (h₁ : tateShift p q m u *ᵥ x = pfaffianPoint W P)
    (h₂ : tateShift p q m u *ᵥ y = pfaffianPoint W Q)
    (h : tateSpan t *ᵥ x = c • y) :
    MovesFive (project a) (pfaffianPoint W P) (pfaffianPoint W Q) := by
  have hd : IsUnit (tateShift p q m u).det :=
    isUnit_iff_ne_zero.mpr ((tate_shift_det p q m u).1.trans_ne (pow_ne_zero _ hu))
  have he : a.val.2.val *ᵥ pfaffianPoint W P = ((-t^6)⁻¹*c) • pfaffianPoint W Q := by
    rw [ha,←h₁,←h₂,Matrix.smul_mulVec,←mulVec_mulVec,←mulVec_mulVec,mulVec_mulVec _ _ (tateShift p q m u),
      nonsing_inv_mul _ hd,one_mulVec,h,mulVec_smul,smul_smul]
  refine ⟨a,rfl,_,fun hc => ?_,he⟩
  rw [hc,zero_smul] at he
  have e := congrArg (fun z => (a.val.2⁻¹).val *ᵥ z) he
  rw [mulVec_mulVec,show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,one_mulVec,mulVec_zero] at e
  exact pfaffian_point_nonzero W P e


theorem tate_motion_affine (p q m u t : F) (h : W.toAffine.Nonsingular p q)
    (hu : u ≠ 0) (hm : 2*m*q=3*p^2+W.a₄) (hk : m^2-3*p=t*u^2)
    (hj : 2*m=(1-t)*u) (hq : 2*q= -t*u^3)
    (a : Kernel F)
    (ha : a.val.2.val = (-t^6)⁻¹ • (tateShift p q m u * tateSpan t * (tateShift p q m u)⁻¹))
    (x y : F) (hxy : W.toAffine.Nonsingular x y) (hx : p ≠ x) :
    MovesFive (project a) (pfaffianPoint W (.some x y hxy))
      (pfaffianPoint W (.some p q h + .some x y hxy)) := by
  let X := (x-p)/u^2
  let Y := (y-q-m*u^2*X)/u^3
  have hX : X ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx.symm) (pow_ne_zero _ hu)
  have e₁ : p+u^2*X=x := by dsimp only [X]; field_simp; ring
  have e₂ : q+m*u^2*X+u^3*Y=y := by dsimp only [Y]; field_simp; ring
  obtain ⟨h₁,h₂,h₃⟩ := tate_affine_add W.a₄ W.a₆ p q m u t X Y hu hX
    (shortPoint_equation W p q h) hm hk hj hq (by rw [e₁,e₂]; exact shortPoint_equation W x y hxy)
  obtain ⟨h',e⟩ := shortPoint_add_formula W p q x y h hxy hx
  have hs : (q-y)/(p-x) = m+u*Y/X := by
    rw [←e₂,←e₁,show p-(p+u^2*X) = -u^2*X by ring]
    field_simp
    ring
  rw [e]
  refine tate_motion W p q m u t hu a ha _ _ ![1,X,Y,X^2,X*Y]
    ![1,t*Y/X^2,t^2*(X^2-Y)/X^3,(t*Y/X^2)^2,(t*Y/X^2)*(t^2*(X^2-Y)/X^3)] _
    (by rw [tate_shift_point,e₁,e₂]; rfl) ?_ (tate_affine_span t X Y hX h₁)
  rw [tate_shift_point,pfaffianPoint,hs,←e₁,h₂,h₃]


theorem tate_motion_all (p q m u t : F) (h : W.toAffine.Nonsingular p q)
    (hu : u ≠ 0) (ht : t ≠ 0) (hm : 2*m*q=3*p^2+W.a₄) (hk : m^2-3*p=t*u^2)
    (hj : 2*m=(1-t)*u) (hq : 2*q= -t*u^3)
    (a : Kernel F)
    (ha : a.val.2.val = (-t^6)⁻¹ • (tateShift p q m u * tateSpan t * (tateShift p q m u)⁻¹))
    (Q : W.toAffine.Point) :
    MovesFive (project a) (pfaffianPoint W Q) (pfaffianPoint W (.some p q h + Q)) := by
  have hq' : q ≠ 0 := by
    intro e
    exact (mul_ne_zero (neg_ne_zero.mpr ht) (pow_ne_zero 3 hu)) (by rw [←hq,e,mul_zero])
  cases Q with
  | zero =>
    rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl,add_zero]
    refine tate_motion W p q m u t hu a ha _ _ ((u^5)⁻¹ • ![0,0,0,0,1]) ![1,0,0,0,0] (u^5)⁻¹ ?_ ?_ ?_
    · rw [mulVec_smul,tate_shift_origin,inv_smul_smul₀ (pow_ne_zero _ hu)]
      rfl
    · simpa [pfaffianPoint] using tate_shift_point p q m u 0 0
    · rw [mulVec_smul,(tate_span_zero t).2.2]
  | some x y hxy =>
    by_cases hx : p = x
    · subst x
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((shortPoint_equation W p y hxy).trans
        (shortPoint_equation W p q h).symm) with e | e
      · subst y
        obtain ⟨h',e⟩ := marked_double_data W p q h hq' m (t*u^2) hm hk.symm
        rw [show (Affine.Point.some p q h : W.toAffine.Point) + .some p q hxy = _ from
          (two_nsmul _).symm.trans e]
        refine tate_motion W p q m u t hu a ha _ _ ![1,0,0,0,0] ![1,t,t^2,t^2,t^3] _
          (by simpa [pfaffianPoint] using tate_shift_point p q m u 0 0) ?_ (tate_span_zero t).1
        rw [pfaffianPoint,show t^3 = t*t^2 by ring,tate_shift_point]
        have he : q+m*u^2*t+u^3*t^2 = -(q+m*(t*u^2)) := by
          linear_combination hq+u^2*t*hj
        rw [he,mul_comm t (u^2)]
      · subst y
        have e' : (Affine.Point.some p q h : W.toAffine.Point) + .some p (-q) hxy = 0 := by
          rw [←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]
          exact ⟨rfl,rfl⟩
        rw [e']
        refine tate_motion W p q m u t hu a ha _ _ ![1,0,t,0,0] ((u^5)⁻¹ • ![0,0,0,0,1])
          ((-t^4)*u^5) ?_ ?_ ?_
        · simpa [pfaffianPoint,show q+u^3*t= -q by linear_combination hq] using tate_shift_point p q m u 0 t
        · rw [mulVec_smul,tate_shift_origin,inv_smul_smul₀ (pow_ne_zero _ hu)]
          rfl
        · rw [(tate_span_zero t).2.1,mul_smul,smul_inv_smul₀ (pow_ne_zero _ hu)]
    · exact tate_motion_affine W p q m u t h hu hm hk hj hq a ha x y hxy hx

abbrev PfaffianStab := stabilizer (GroupFive F) (SectionKernel.pfaffianSection W.a₄ W.a₆)

theorem pfaffian_translation_exists (P : W.toAffine.Point) (hP : 5 • P = 0) :
    ∃ g : PfaffianStab W, ∀ Q, MovesFive g.val (pfaffianPoint W Q) (pfaffianPoint W (P+Q)) := by
  cases P with
  | zero =>
    refine ⟨1,fun Q => ?_⟩
    rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl,zero_add]
    exact ⟨1,map_one _,1,one_ne_zero,by change (1 : Matrix (Fin 5) (Fin 5) F) *ᵥ _ = _; rw [one_mulVec,one_smul]⟩
  | some p q h =>
    obtain ⟨m,u,t,hu,ht,hm,hk,hj,hq⟩ := tate_five_data W p q h hP
    obtain ⟨a,ha,hg⟩ := tate_translation_lift W.a₄ W.a₆ p q m u t hu ht
      (shortPoint_equation W p q h) hm hk hj hq
    exact ⟨⟨project a,ha⟩,tate_motion_all W p q m u t h hu ht hm hk hj hq a hg⟩

end SelmerRank.HigherSiegel
