import SelmerRank.HigherQuadricPointKernel
import SelmerRank.HigherQuadricPencilLift

/-! The kernel of the pencil projection is detected by the image of infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup WeilPairAction WeilPairStabilizer
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem quadric_lift_equations (g : QuadricStab W) (hp : pencilTorsion W g = 0)
    (a : Kernel F) (ha : project a = g.val) :
    let x := SectionKernel.quadricSection W.a₄ W.a₆
    quadricVectorTransform x a.val.1.val a.val.2.val = x ∧
      ∃ c : F, a.val.1.val = c • 1 ∧ a.val.2.val.det = (c⁻¹)^2 ∧
        a.val.2.val.transpose * (quadricCoordinates x).1 * a.val.2.val = c⁻¹ • (quadricCoordinates x).1 ∧
        a.val.2.val.transpose * (quadricCoordinates x).2 * a.val.2.val = c⁻¹ • (quadricCoordinates x).2 := by
  dsimp only
  let x := SectionKernel.quadricSection W.a₄ W.a₆
  have h : quadricVectorTransform x a.val.1.val a.val.2.val = x := by
    rw [←QuadricAdelicAction.smul_project,ha,inv_smul_eq_iff]
    exact g.property.symm
  have hp' : ProjGenLinGroup.mk a.val.1 = 1 := by
    rw [←pencil_project,ha]
    exact (pencil_torsion_zero W g).mp hp
  obtain ⟨c,hc,hg,h₁,h₂⟩ := pencil_kernel_pair x a h hp'
  refine ⟨h,c,hg,?_,h₁,h₂⟩
  have he := (four F).character a
  rw [pow_one] at he
  change a.val.1.val.det * a.val.2.val.det = 1 at he
  rw [hg,det_smul,det_one,Fintype.card_fin,mul_one] at he
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_right he

theorem quadric_kernel_image (g : QuadricStab W) (hp : pencilTorsion W g = 0)
    (Q : W.toAffine.Point) (h : MovesFour g.val (quadricPoint W 0) (quadricPoint W Q)) :
    2 • Q = 0 := by
  obtain ⟨a,ha,r,hr,e⟩ := h
  obtain ⟨_,c,_,_,h₁,h₂⟩ := quadric_lift_equations W g hp a ha
  have he := kernel_infinity_y W.a₄ W.a₆ a.val.2 c⁻¹ h₁ h₂
  cases Q with
  | zero => exact nsmul_zero _
  | some x y hy =>
    have h' := congrFun e 2
    change (a.val.2.val *ᵥ ![0,0,0,1]) 2 = r*y at h'
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,he,hr] at h'
    subst y
    rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
    simp [Affine.negY]

theorem quadric_kernel_origin (g : QuadricStab W) (hp : pencilTorsion W g = 0)
    (h : MovesFour g.val (quadricPoint W 0) (quadricPoint W 0)) : g = 1 := by
  obtain ⟨a,ha,r,hr,e⟩ := h
  obtain ⟨hf,c,hg,hd,h₁,h₂⟩ := quadric_lift_equations W g hp a ha
  have hy := kernel_infinity_scalar W.a₄ W.a₆ a.val.2 c⁻¹ r hr hd h₁ h₂ e
  let x := SectionKernel.quadricSection W.a₄ W.a₆
  have hx : x ≠ 0 := fun h => one_ne_zero (congrFun h 3)
  let C := four F
  have he := scalar_unique C x hx (scale_four x) (x:=a) (y:=1) hf
    (by rw [←C.act_project,map_one,inv_one,C.act_one]) c r hr
    (by rw [map_one]; exact hg) (by rw [map_one]; exact hy)
  rw [map_one] at he
  exact Subtype.ext (ha.symm.trans he)

omit [W.IsShortNF] [W.IsElliptic] in
theorem quadric_motion_unique {g : GroupFour F} {P Q R : W.toAffine.Point}
    (h : MovesFour g (quadricPoint W P) (quadricPoint W Q))
    (h' : MovesFour g (quadricPoint W P) (quadricPoint W R)) : Q = R := by
  have he := moves_four_mul h' (moves_four_inv h)
  rw [mul_inv_cancel] at he
  obtain ⟨c,hc,e⟩ := moves_four_one he
  exact quadric_point_eq W _ _ c hc e

theorem quadric_origin_exists (g : QuadricStab W) :
    ∃ Q, MovesFour g.val (quadricPoint W 0) (quadricPoint W Q) := by
  obtain ⟨v,hv⟩ := moves_four_exists g.val (quadricPoint W 0)
  have he := moves_four_point hv _ (quadric_point_mem W 0)
  rw [g.property] at he
  obtain ⟨Q,c,hc,hq⟩ := quadric_point_onto W v (moves_four_nonzero hv (quadric_point_nonzero W _)) he
  obtain ⟨a,ha,r,hr,e⟩ := hv
  exact ⟨Q,a,ha,r*c,mul_ne_zero hr hc,by rw [e,hq,smul_smul]⟩

theorem quadric_image_four [IsAlgClosed F] (g : QuadricStab W) (Q : W.toAffine.Point)
    (h : MovesFour g.val (quadricPoint W 0) (quadricPoint W Q)) :
    pencilTorsion W g = 2 • Q ∧ 4 • Q = 0 := by
  obtain ⟨R,hR⟩ := geometric_doubling_surjective W (pencilTorsion W g)
  change 2 • R = _ at hR
  have ht : 2 • pencilTorsion W g = 0 := (QuarticPoint.equiv W (pencilStab W g)).property
  obtain ⟨a,ha,hm⟩ := quadric_translation_exists W R
    (by rw [show (4:ℕ) = 2*2 by rfl,mul_nsmul,hR,ht])
  have e : pencilTorsion W (a⁻¹*g) = 0 := by
    apply add_left_cancel (a:=pencilTorsion W a)
    rw [←pencil_torsion_add,mul_inv_cancel_left,ha,hR,add_zero]
  have hv := hm (Q-R)
  rw [add_sub_cancel] at hv
  have hk := quadric_kernel_image W (a⁻¹*g) e _ (moves_four_mul (moves_four_inv hv) h)
  rw [nsmul_sub,sub_eq_zero,hR] at hk
  exact ⟨hk.symm,by rw [show (4:ℕ) = 2*2 by rfl,mul_nsmul,hk,ht]⟩

theorem quadric_stab_unique [IsAlgClosed F] (g g' : QuadricStab W) (Q : W.toAffine.Point)
    (h : MovesFour g.val (quadricPoint W 0) (quadricPoint W Q))
    (h' : MovesFour g'.val (quadricPoint W 0) (quadricPoint W Q)) : g = g' := by
  apply inv_mul_eq_one.mp
  have he := moves_four_mul (moves_four_inv h) h'
  exact quadric_kernel_origin W _ (by
    rw [(quadric_image_four W _ _ he).1,nsmul_zero]) he

def quadricEval [IsAlgClosed F] (g : QuadricStab W) : {Q : W.toAffine.Point // 4 • Q = 0} :=
  ⟨(quadric_origin_exists W g).choose,(quadric_image_four W g _ (quadric_origin_exists W g).choose_spec).2⟩

theorem quadric_eval_motion [IsAlgClosed F] (g : QuadricStab W) :
    MovesFour g.val (quadricPoint W 0) (quadricPoint W (quadricEval W g).val) :=
  (quadric_origin_exists W g).choose_spec

theorem quadric_eval_bijective [IsAlgClosed F] : Function.Bijective (quadricEval W) := by
  constructor
  · intro g g' h
    exact quadric_stab_unique W g g' _ (quadric_eval_motion W g) (h.symm ▸ quadric_eval_motion W g')
  · intro Q
    obtain ⟨g,_,h⟩ := quadric_translation_exists W Q.val Q.property
    have he := h 0
    rw [add_zero] at he
    exact ⟨g,Subtype.ext (quadric_motion_unique W (quadric_eval_motion W g) he)⟩

def quadricRho [IsAlgClosed F] : {Q : W.toAffine.Point // 4 • Q = 0} ≃ QuadricStab W :=
  (Equiv.ofBijective _ (quadric_eval_bijective W)).symm

theorem quadric_rho_motion [IsAlgClosed F] (P : {Q : W.toAffine.Point // 4 • Q = 0})
    (Q : W.toAffine.Point) :
    MovesFour (quadricRho W P).val (quadricPoint W Q) (quadricPoint W (P.val+Q)) := by
  obtain ⟨g,_,h⟩ := quadric_translation_exists W P.val P.property
  have he := h 0
  rw [add_zero] at he
  have hj := quadric_eval_motion W (quadricRho W P)
  rw [show quadricEval W (quadricRho W P) = P from (quadricRho W).symm_apply_apply P] at hj
  rw [quadric_stab_unique W _ g _ hj he]
  exact h Q

end SelmerRank.HigherSiegel
