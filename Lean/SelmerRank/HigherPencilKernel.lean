import SelmerRank.HigherPencilAction
import SelmerRank.QuadricAdelicMass

/-! A projectively trivial pencil change fixing a regular model
has order dividing two in the central quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup WeilPairAction WeilPairStabilizer
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
theorem diagonal_involution (U : GL (Fin 4) F) (b : Fin 4 → Bool) :
    let A := U.val * diagonal (fun i => if b i then 1 else -1) * (U⁻¹).val
    A * A = 1 := by
  let D := diagonal (fun i => if b i then (1:F) else -1)
  have hD : D * D = 1 := by
    rw [show D = _ from rfl,diagonal_mul_diagonal]
    ext i j
    rw [diagonal_apply,one_apply]
    by_cases he : i = j
    · subst j
      by_cases h : b i = true <;> simp [h]
    · simp [he]
  change (U.val * D * (U⁻¹).val) * (U.val * D * (U⁻¹).val) = _
  rw [←mul_assoc,←mul_assoc,mul_assoc (U.val * D) (U⁻¹).val U.val,
    show (U⁻¹).val * U.val = 1 from U.inv_val,mul_one,mul_assoc U.val D D,hD,mul_one]
  exact U.val_inv

theorem pencil_kernel_pair (x : Fin 20 → F) (a : Kernel F)
    (h : quadricVectorTransform x a.val.1.val a.val.2.val = x)
    (hp : ProjGenLinGroup.mk a.val.1 = 1) :
    ∃ c : F, c ≠ 0 ∧ a.val.1.val = c • 1 ∧
      a.val.2.val.transpose * (quadricCoordinates x).1 * a.val.2.val = c⁻¹ • (quadricCoordinates x).1 ∧
      a.val.2.val.transpose * (quadricCoordinates x).2 * a.val.2.val = c⁻¹ • (quadricCoordinates x).2 := by
  let Q := (quadricCoordinates x).1
  let P := (quadricCoordinates x).2
  have ha : QuadricStabilizer.Fixes Q P a.val := by
    refine ⟨?_,?_⟩
    · have he := (four F).character a
      rw [pow_one] at he
      exact he
    · have hx : quadricCoordinates (quadricVectorTransform x a.val.1.val a.val.2.val) =
          quadricPairTransform Q P a.val.1.val.transpose a.val.2.val := by
        change (quadricTensor (quadricVectorTransform x _ _) 0,quadricTensor (quadricVectorTransform x _ _) 1) =
          quadricPairTransform (quadricTensor x 0) (quadricTensor x 1) a.val.1.val.transpose a.val.2.val
        rw [matrixSpanTransform_quadric (quadricTensor x) _ _,quadricVectorTransform_tensor]
      rw [h] at hx
      exact hx.symm
  have hi : QuadricStabilizer.Fixes Q P 1 := by
    change (1 : Matrix (Fin 2) (Fin 2) F).det * (1 : Matrix (Fin 4) (Fin 4) F).det = 1 ∧
      quadricPairTransform Q P (1 : Matrix (Fin 2) (Fin 2) F).transpose 1 = (Q,P)
    simp [quadricPairTransform]
  obtain ⟨c,hc,hg,hh⟩ := QuadricStabilizer.fiber Q P a.val 1 ha hi (by rw [hp]; exact (map_one _).symm)
  exact ⟨c,hc,hg,by simpa only [Prod.snd_one,inv_one,one_mul] using hh⟩

theorem pencil_kernel_square [IsAlgClosed F] (x : Fin 20 → F) (hd : quadricDiscriminant x ≠ 0)
    (g : GroupFour F) (h : g • x = x) (hp : pencilMap g = 1) : g * g = 1 := by
  let C := four F
  obtain ⟨a,ha⟩ := project_surjective g⁻¹
  have ha' : (project a)⁻¹ • x = x := by rw [ha,inv_inv,h]
  have hw := (QuadricAdelicAction.smul_project a x).symm.trans ha'
  have hp' : ProjGenLinGroup.mk a.val.1 = 1 := by
    rw [←pencil_project,ha,map_inv,hp,inv_one]
  obtain ⟨c,hc,hg,h₁,h₂⟩ := pencil_kernel_pair x a hw hp'
  obtain ⟨U,hU⟩ := QuadricPencil.kernel _ _ (quadricCoordinates_symmetric x).1
    (quadricCoordinates_symmetric x).2 hd
  obtain ⟨b,r,hr,hh⟩ := hU a.val.2 c⁻¹ (inv_ne_zero hc) h₁ h₂
  have hfix : C.transform x (C.span (a*a)) (C.quad (a*a)) = x := by
    rw [←C.act_project, map_mul,_root_.mul_inv_rev,C.act_mul]
    exact (congrArg (fun y => (project a)⁻¹ • y) ha').trans ha'
  have hzero := QuadricAdelicAction.nonzero x hd
  have he := scalar_unique C x hzero (scale_four x) hfix (by rw [←C.act_project,map_one,inv_one,C.act_one])
    (c*c) (r*r) (mul_ne_zero hr hr) (by
      rw [map_mul,map_one]
      change a.val.1.val * a.val.1.val = _
      rw [hg,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]) (by
      rw [map_mul,map_one]
      change a.val.2.val * a.val.2.val = _
      rw [hh,smul_mul_assoc,mul_smul_comm,diagonal_involution,smul_smul])
  rw [map_mul,map_one] at he
  change project a * project a = 1 at he
  rw [ha,←_root_.mul_inv_rev,inv_eq_one] at he
  exact he

end SelmerRank.HigherSiegel
