import SelmerRank.HigherPfaffianCompanion
import SelmerRank.HigherPfaffianTateTranslation
import SelmerRank.HigherPfaffianQuintuple
import SelmerRank.HigherPfaffianMove
import SelmerRank.HigherPfaffianPoints

/-! The proper isomorphism from the section to the marked model
sends the negative division point to the marked rational coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F] [CharZero F]

theorem marked_pfaffian_lift (A B p q m u h L : F)
    (hu : u ≠ 0) (hh : h ≠ 0) (hL : L ≠ 0) (hr : 1+h ≠ 0)
    (he : q^2=p^3+A*p+B) (hm : 2*m*q=3*p^2+A) (hk : m^2-3*p=(1+h)*(h*L)*u^2)
    (hj : 2*m=(1-h*L)*u) (hq : 2*q= -((1+h)*(h*L))*u^3) :
    let z := (1+h)*(L-1)*L
    let w := (1+h)*(h*L)-((1+h)*(L-1)+(1-h*L))*z
    ∃ t : GroupFive F, t • SectionKernel.pfaffianSection A B =
      markedPfaffian A (p+u^2*z) (q+m*u^2*z+u^3*w) ∧
      MovesFive t ![1,p,-q,p^2,p*(-q)] ![0,0,0,1,0] := by
  let r := 1+h
  let j := 1-h*L
  let t := r*(h*L)
  let z := r*(L-1)*L
  let w := t-(r*(L-1)+j)*z
  let S := tateShift p q m u
  let J := tateBasis p q m u
  let T := markedTateShift p q m u
  let V := markedTateBasis p m u
  let x := SectionKernel.pfaffianSection A B
  let y := markedPfaffian A (p+u^2*z) (q+m*u^2*z+u^3*w)
  let ω := r^3*h^6*L^4
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hh)) (pow_ne_zero _ hL)
  have ht : t ≠ 0 := mul_ne_zero hr (mul_ne_zero hh hL)
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr ((tate_shift_det p q m u).1.trans_ne (pow_ne_zero _ hu))
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr ((tate_shift_det p q m u).2.trans_ne (pow_ne_zero _ hu))
  have hd : (T * markedSpan h L * S⁻¹).det * (V * markedCompanion h L * J⁻¹).det^2 =
      (u^5 * ω / u^7)^5 := by
    simp only [T,V,S,J,ω,r,det_mul,det_nonsing_inv,Ring.inverse_eq_inv,
      (tate_shift_det p q m u).1,(tate_shift_det p q m u).2,(marked_tate_det p q m u).1,
      (marked_tate_det p q m u).2,(marked_companion_det h L).1,(marked_companion_det h L).2]
    field_simp
  have hc : u^5 * ω / u^7 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hu) hω) (pow_ne_zero _ hu)
  have hf (v : Fin 5 → F) : V.transpose * pfaffianForm y (T *ᵥ v) * V =
      u^5 • (-markedTateForm j t z w (w+j*z-t) v) := by
    rw [smul_neg]
    exact marked_tate_change A p q m u j t z w hm hk hj hq v
  obtain ⟨a,ha,hb⟩ := pfaffian_form_lift x y _ _ _ hc hd
    (tate_conjugate _ _ _ _ S T J V _ _ _ _ _ hS hJ (pow_ne_zero _ hu)
      (tate_change A B p q m u j t he hm hk hj hq) hf (marked_companion_form h L))
  refine ⟨project a,ha,a,rfl,(u^5*ω/u^7)⁻¹*(-(t^3*h))*u^4,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero hc) (neg_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero 3 ht) hh))) (pow_ne_zero 4 hu)
  have e : S *ᵥ ![1,0,t,0,0] = ![1,p,-q,p^2,p*(-q)] := by
    funext i
    fin_cases i <;> simp [S,tateShift,Matrix.mulVec,dotProduct,Fin.sum_univ_five,t,r]
    · linear_combination hq
    · linear_combination p*hq
  rw [hb,←e,Matrix.smul_mulVec,mulVec_mulVec,Matrix.mul_assoc (T * markedSpan h L),nonsing_inv_mul _ hS,
    Matrix.mul_one,←mulVec_mulVec,marked_span_point,mulVec_smul,smul_smul,←smul_smul ((u^5*ω/u^7)⁻¹*(-(t^3*h))) (u^4)]
  congr 1
  funext i
  fin_cases i <;> simp [T,markedTateShift,Matrix.mulVec,dotProduct,Fin.sum_univ_five]

variable (W : WeierstrassCurve F) [W.IsShortNF]

theorem marked_pfaffian_quintuple (Q : W.toAffine.Point) (h₃ : 3 • Q ≠ 0)
    (h₄ : 4 • Q ≠ 0) (h₅ : 5 • Q ≠ 0) :
    ∃ p q : F, ∃ h : W.toAffine.Nonsingular p q, 5 • Q = .some p q h ∧
      ∃ t : GroupFive F, t • SectionKernel.pfaffianSection W.a₄ W.a₆ = markedPfaffian W.a₄ p q ∧
        MovesFive t (pfaffianPoint W (-Q)) ![0,0,0,1,0] := by
  cases Q with
  | zero => exact (h₅ (nsmul_zero _)).elim
  | some p q hp =>
    obtain ⟨m,u,h,L,hu,hh,hL,hr,hm,hk,hj,hq⟩ := marked_tate_parameters W p q hp h₃ h₄ h₅
    obtain ⟨h',e⟩ := marked_tate_steps W p q hp m u h L hu hL hh hr hm hk hj hq
    obtain ⟨t,ht,he⟩ := marked_pfaffian_lift W.a₄ W.a₆ p q m u h L hu hh hL hr
      (shortPoint_equation W p q hp) hm hk hj hq
    refine ⟨_,_,h',e,t,ht,?_⟩
    rw [Affine.Point.neg_some,pfaffianPoint,shortPoint_negY]
    exact he

end SelmerRank.HigherSiegel
