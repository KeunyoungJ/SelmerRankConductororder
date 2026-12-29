import SelmerRank.HigherPfaffianOriginRows
import SelmerRank.HigherPfaffianMotion
import SelmerRank.HigherPfaffianFlex

/-! Evaluation at infinity detects an element of the proper
stabilizer and takes values in the five-torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup WeilPairAction
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

omit [W.IsShortNF] [W.IsElliptic] in
theorem pfaffian_motion_unique {g : GroupFive F} {P Q R : W.toAffine.Point}
    (h : MovesFive g (pfaffianPoint W P) (pfaffianPoint W Q))
    (h' : MovesFive g (pfaffianPoint W P) (pfaffianPoint W R)) : Q = R := by
  have he := moves_five_mul h' (moves_five_inv h)
  rw [mul_inv_cancel] at he
  obtain ⟨c,hc,e⟩ := moves_five_one he
  exact pfaffian_point_eq W _ _ c hc e

theorem pfaffian_origin_exists (g : PfaffianStab W) :
    ∃ Q, MovesFive g.val (pfaffianPoint W 0) (pfaffianPoint W Q) := by
  obtain ⟨v,hv⟩ := moves_five_exists g.val (pfaffianPoint W 0)
  have he := moves_five_point hv _ (pfaffian_point_mem W 0)
  rw [g.property] at he
  obtain ⟨Q,c,hc,hq⟩ := pfaffian_point_onto W v (moves_five_nonzero hv (pfaffian_point_nonzero W _)) he
  obtain ⟨a,ha,r,hr,e⟩ := hv
  exact ⟨Q,a,ha,r*c,mul_ne_zero hr hc,by rw [e,hq,smul_smul]⟩

theorem pfaffian_image_five [IsAlgClosed F] (g : PfaffianStab W) (Q : W.toAffine.Point)
    (h : MovesFive g.val (pfaffianPoint W 0) (pfaffianPoint W Q)) : 5 • Q = 0 := by
  obtain ⟨a,ha,r,hr,e⟩ := h
  let P := (a.val.2⁻¹).val
  apply pfaffian_line_torsion W Q (P 0)
  intro R
  change (P *ᵥ pfaffianPoint W R) 0 = 0 ↔ R = Q
  constructor
  · intro hv
    have hm : MovesFive g.val⁻¹ (pfaffianPoint W R) (P *ᵥ pfaffianPoint W R) :=
      ⟨a⁻¹,by rw [map_inv,ha],1,one_ne_zero,(one_smul _ _).symm⟩
    have hp := moves_five_point hm _ (pfaffian_point_mem W R)
    have he : g.val⁻¹ • SectionKernel.pfaffianSection W.a₄ W.a₆ = SectionKernel.pfaffianSection W.a₄ W.a₆ :=
      inv_smul_eq_iff.mpr g.property.symm
    rw [he] at hp
    obtain ⟨U,c,hc,hu⟩ := pfaffian_point_onto W _ (moves_five_nonzero hm (pfaffian_point_nonzero W R)) hp
    have hz : U = 0 := by
      rw [hu] at hv
      cases U with
      | zero => rfl
      | some x y hxy => exact (hc (by simpa [pfaffianPoint] using hv)).elim
    rw [hz] at hu
    have hm' : MovesFive g.val⁻¹ (pfaffianPoint W R) (pfaffianPoint W 0) :=
      ⟨a⁻¹,by rw [map_inv,ha],c,hc,hu⟩
    have hh := moves_five_inv hm'
    rw [inv_inv] at hh
    exact pfaffian_motion_unique W hh ⟨a,ha,r,hr,e⟩
  · rintro rfl
    rw [←inv_smul_smul₀ hr (pfaffianPoint W R),←e,mulVec_smul,mulVec_mulVec,
      show P * a.val.2.val = 1 from a.val.2.inv_val,one_mulVec]
    simp [pfaffianPoint]


omit [W.IsShortNF] [W.IsElliptic] in
theorem pfaffian_kernel_origin (g : PfaffianStab W)
    (h : MovesFive g.val (pfaffianPoint W 0) (pfaffianPoint W 0)) : g = 1 := by
  obtain ⟨a,ha,r,hr,e⟩ := h
  let P := (a.val.1⁻¹).val
  let G := a.val.2.val
  let x := SectionKernel.pfaffianSection W.a₄ W.a₆
  have hf : pfaffianVectorTransform x G a.val.1.val = x := by
    rw [←PfaffianAdelicAction.smul_project,ha,inv_smul_eq_iff]
    exact g.property.symm
  have he (u : Fin 5 → F) : P.transpose * pfaffianForm x u * P = pfaffianForm x (G *ᵥ u) := by
    have hw := pfaffian_form_transform x G a.val.1.val u
    rw [hf] at hw
    rw [hw,←Matrix.mul_assoc,←Matrix.mul_assoc,←transpose_mul,
      show a.val.1.val * P = 1 from a.val.1.val_inv,transpose_one,one_mul,
      Matrix.mul_assoc,show a.val.1.val * P = 1 from a.val.1.val_inv,mul_one]
  have hP : P.det ≠ 0 := (a.val.1⁻¹).det_ne_zero
  have hd : G.det = P.det^2 := by
    have h := (five F).character a
    change G.det * a.val.1.val.det^2 = 1 at h
    apply mul_right_cancel₀ (pow_ne_zero 2 a.val.1.det_ne_zero)
    rw [h,←mul_pow,←det_mul,show P * a.val.1.val = 1 from a.val.1.inv_val,det_one,one_pow]
  obtain ⟨c,hc,hp,hg⟩ := pfaffian_wedge_scalar W.a₄ W.a₆ P G he hP hd r hr e
  have hh : a⁻¹ = central (Units.mk0 c hc) := by
    apply (five F).ext
    · change (a.val.2⁻¹).val = (GeneralLinearGroup.scalar (Fin 5) ((Units.mk0 c hc) ^ (-2:ℤ))).val
      rw [scalar_neg_two]
      change (a.val.2⁻¹).val = c⁻¹ ^ 2 • 1
      apply (show IsUnit G from a.val.2.isUnit).mul_right_cancel
      rw [show (a.val.2⁻¹).val * G = 1 from a.val.2.inv_val,hg,
        Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,←mul_pow,inv_mul_cancel₀ hc,one_pow,one_smul]
    · change P = (GeneralLinearGroup.scalar (Fin 5) ((Units.mk0 c hc) ^ (1:ℤ))).val
      rw [scalar_one]
      exact hp
  apply Subtype.ext
  change g.val = 1
  rw [←ha,←inv_eq_one,←map_inv,hh,project_central]


omit [W.IsShortNF] [W.IsElliptic] in
theorem pfaffian_stab_unique (g g' : PfaffianStab W) (Q : W.toAffine.Point)
    (h : MovesFive g.val (pfaffianPoint W 0) (pfaffianPoint W Q))
    (h' : MovesFive g'.val (pfaffianPoint W 0) (pfaffianPoint W Q)) : g = g' := by
  apply inv_mul_eq_one.mp
  exact pfaffian_kernel_origin W _ (moves_five_mul (moves_five_inv h) h')

def pfaffianRhoChoice (P : {Q : W.toAffine.Point // 5 • Q = 0}) : PfaffianStab W :=
  (pfaffian_translation_exists W P.val P.property).choose

omit [W.IsElliptic] in
theorem pfaffian_choice_motion (P : {Q : W.toAffine.Point // 5 • Q = 0}) (Q : W.toAffine.Point) :
    MovesFive (pfaffianRhoChoice W P).val (pfaffianPoint W Q) (pfaffianPoint W (P.val+Q)) :=
  (pfaffian_translation_exists W P.val P.property).choose_spec Q

theorem pfaffian_choice_bijective [IsAlgClosed F] : Function.Bijective (pfaffianRhoChoice W) := by
  constructor
  · intro P Q he
    have hp := pfaffian_choice_motion W P 0
    have hq := pfaffian_choice_motion W Q 0
    rw [he,add_zero] at hp
    rw [add_zero] at hq
    exact Subtype.ext (pfaffian_motion_unique W hp hq)
  · intro g
    obtain ⟨Q,hQ⟩ := pfaffian_origin_exists W g
    let P : {Q : W.toAffine.Point // 5 • Q = 0} := ⟨Q,pfaffian_image_five W g Q hQ⟩
    have hp := pfaffian_choice_motion W P 0
    rw [add_zero] at hp
    exact ⟨P,pfaffian_stab_unique W _ g Q hp hQ⟩

def pfaffianRho [IsAlgClosed F] : {Q : W.toAffine.Point // 5 • Q = 0} ≃ PfaffianStab W :=
  Equiv.ofBijective _ (pfaffian_choice_bijective W)

theorem pfaffian_rho_motion [IsAlgClosed F] (P : {Q : W.toAffine.Point // 5 • Q = 0})
    (Q : W.toAffine.Point) :
    MovesFive (pfaffianRho W P).val (pfaffianPoint W Q) (pfaffianPoint W (P.val+Q)) :=
  pfaffian_choice_motion W P Q

end SelmerRank.HigherSiegel
