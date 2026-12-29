import SelmerRank.HigherPfaffianUnitOrbit
import SelmerRank.HigherPfaffianSoluble

/-! Two proper transporters from a single model to a fixed short section differ by translation on the curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix WeierstrassCurve MulAction
open scoped Classical MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel PfaffianWeilGroup WeilPairAction
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

variable [CharZero F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem unit_motion (x : Fin 50 → F) (G H G' H' : M)
    (hd : G.det*H.det^2 = 1) (hd' : G'.det*H'.det^2 = 1)
    (he : pfaffianVectorTransform x G H = SectionKernel.pfaffianSection W.a₄ W.a₆)
    (he' : pfaffianVectorTransform x G' H' = SectionKernel.pfaffianSection W.a₄ W.a₆) :
    ∃ T : W.toAffine.Point, ∀ R : W.toAffine.Point, ∃ c : F, c ≠ 0 ∧
      G' *ᵥ pfaffianPoint W R = c • (G *ᵥ pfaffianPoint W (T + R)) := by
  obtain ⟨a,ha,hb⟩ := (five F).lift G H hd
  obtain ⟨b,hc,hf⟩ := (five F).lift G' H' hd'
  change a.val.2.val = G at ha
  change a.val.1.val = H at hb
  change b.val.2.val = G' at hc
  change b.val.1.val = H' at hf
  let D := SectionKernel.pfaffianSection W.a₄ W.a₆
  have h₁ : project a • D = x := by
    unfold D
    rw [←he,←ha,←hb,←PfaffianAdelicAction.smul_project,smul_inv_smul]
  have h₂ : project b • D = x := by
    unfold D
    rw [←he',←hc,←hf,←PfaffianAdelicAction.smul_project,smul_inv_smul]
  let t : PfaffianStab W := ⟨(project a)⁻¹ * project b,by
    rw [mem_stabilizer_iff]
    change _ • D = D
    rw [mul_smul,h₂,←h₁,inv_smul_smul]⟩
  obtain ⟨P,hP⟩ := (pfaffianRho W).surjective t
  refine ⟨P.val,fun R => ?_⟩
  have h₀ := pfaffian_rho_motion W P R
  rw [hP] at h₀
  have h₃ : MovesFive (project a) (pfaffianPoint W (P.val + R)) (G *ᵥ pfaffianPoint W (P.val + R)) :=
    ⟨a,rfl,1,one_ne_zero,by rw [ha,one_smul]⟩
  have h₄ := moves_five_mul h₃ h₀
  change MovesFive (project a * ((project a)⁻¹ * project b)) _ _ at h₄
  rw [←mul_assoc,mul_inv_cancel,one_mul] at h₄
  exact pfaffian_moved_eq ⟨b,rfl,1,one_ne_zero,by rw [hc,one_smul]⟩ h₄

end SelmerRank.HigherRecord
