import SelmerRank.HigherQuadricMarkedChange

/-! Lift the explicit change of the marked pair to a proper
transformation of the doubled Gram coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F] [CharZero F]

theorem marked_pair_lift (A B p q m k e n v z : F) (hq : q ≠ 0) (he' : e ≠ 0)
    (h : q^2=p^3+A*p+B) (hm : 2*m*q=3*p^2+A) (hk : k=m^2-3*p)
    (he : e=2*q+2*m*k) (hn : 2*q*n=k) (hv : e*v=-(k^2)) (hz : z=v^2-2*m*v-k) :
    ∃ a : Kernel F, project a • SectionKernel.quadricSection A B =
      markedQuadric A (p+z) (q+m*z+v*(k-z)) ∧
      a.val.2.val *ᵥ ![1,p,-q,p^2] = (-2*q*e) • ![0,0,1,0] := by
  let S := markedSource p q m
  let T := markedTarget p q m
  let J := markedSourcePair p
  let L := markedTargetPair m
  let H := markedChange q m k e n v
  let R := markedRelation k e
  obtain ⟨hS,hT,hJ,hL⟩ := marked_det p q m
  obtain ⟨hH,hR⟩ := marked_change_det q m k e n v he hn
  have hS' : IsUnit S.det := isUnit_iff_ne_zero.mpr (hS.trans_ne one_ne_zero)
  have hJ' : IsUnit J.det := isUnit_iff_ne_zero.mpr (hJ.trans_ne one_ne_zero)
  have hd : (T*H*S⁻¹).det = (L*R*J⁻¹).det := by
    simp only [S,T,H,L,R,J,det_mul,det_nonsing_inv,hS,hT,hH,hL,hR,hJ]
  have hr : (L*R*J⁻¹).det ≠ 0 := by
    simp only [L,R,J,det_mul,det_nonsing_inv,hL,hR,hJ,Ring.inverse_eq_inv,inv_one,mul_one,one_mul]
    exact pow_ne_zero _ he'
  obtain ⟨a,ha,hm'⟩ := quadric_form_lift (SectionKernel.quadricSection A B)
    (markedQuadric A (p+z) (q+m*z+v*(k-z))) _ _ hd hr (by
      intro x
      let u := S⁻¹ *ᵥ x
      have e₁ : x = S *ᵥ u := by rw [show u = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ hS',one_mulVec]
      rw [e₁,←mulVec_mulVec _ (T*H) S⁻¹,←mulVec_mulVec _ T H,←mulVec_mulVec _ (L*R) J⁻¹,
        ←mulVec_mulVec _ L R,mulVec_mulVec _ S⁻¹ S,
        nonsing_inv_mul _ hS',one_mulVec,show S = _ from rfl,marked_source A B p q m k h hm hk,
        show T = _ from rfl,marked_target A p q m k z _ hm hk,mulVec_mulVec _ J⁻¹,nonsing_inv_mul _ hJ',one_mulVec]
      rw [show H = _ from rfl,marked_change_formula q m k e n v z hq he hn hv hz]
      rw [mulVec_smul,mulVec_smul,mulVec_smul])
  refine ⟨a,ha,?_⟩
  have e₂ : ![1,p,-q,p^2] = S *ᵥ ![1,0,-2*q,0] := by
    funext i
    fin_cases i <;> simp [S,markedSource,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    ring
  rw [hm',e₂,←mulVec_mulVec _ (T*H) S⁻¹,←mulVec_mulVec _ T H,mulVec_mulVec _ S⁻¹ S,
    nonsing_inv_mul _ hS',one_mulVec,show H = _ from rfl,marked_change_point q m k e n v he,mulVec_smul]
  funext i
  fin_cases i <;> simp [T,markedTarget]

end SelmerRank.HigherSiegel
