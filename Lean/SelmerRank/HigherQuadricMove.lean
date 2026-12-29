import SelmerRank.HigherTranslationData
import SelmerRank.HigherLocalModels

/-! The projective action on the point coordinates only uses the
second matrix. This description also works for base change. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherLocalModels
attribute [local instance] QuadricAdelicAction.action
variable {F E : Type} [Field F] [Field E]

def MovesFour (g : GroupFour F) (u v : Fin 4 → F) : Prop :=
  ∃ a : Kernel F, project a = g ∧ ∃ c : F, c ≠ 0 ∧ a.val.2.val *ᵥ u = c • v

theorem moves_four_mul {g h : GroupFour F} {u v w : Fin 4 → F}
    (hg : MovesFour g v w) (hh : MovesFour h u v) : MovesFour (g*h) u w := by
  obtain ⟨a,rfl,c,hc,ha⟩ := hg
  obtain ⟨b,rfl,d,hd,hb⟩ := hh
  refine ⟨a*b,map_mul _ _ _,d*c,mul_ne_zero hd hc,?_⟩
  change (a.val.2.val * b.val.2.val) *ᵥ u = _
  rw [←mulVec_mulVec,hb,mulVec_smul,ha,smul_smul]

theorem moves_four_inv {g : GroupFour F} {u v : Fin 4 → F}
    (h : MovesFour g u v) : MovesFour g⁻¹ v u := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  refine ⟨a⁻¹,map_inv _ _,c⁻¹,inv_ne_zero hc,?_⟩
  change (a.val.2⁻¹).val *ᵥ v = _
  rw [←inv_smul_smul₀ hc v,←ha,mulVec_smul,mulVec_mulVec,
    show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,one_mulVec]

theorem moves_four_map (φ : F →+* E) {g : GroupFour F} {u v : Fin 4 → F}
    (h : MovesFour g u v) : MovesFour (liftGroup φ g) (φ ∘ u) (φ ∘ v) := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  refine ⟨liftKernel φ a,rfl,φ c,(map_ne_zero φ).mpr hc,?_⟩
  funext i
  change (a.val.2.val.map φ *ᵥ (φ ∘ u)) i = φ c * φ (v i)
  rw [←φ.map_mulVec,ha]
  exact map_mul φ _ _

theorem moves_four_one {u v : Fin 4 → F} (h : MovesFour 1 u v) :
    ∃ c : F, c ≠ 0 ∧ u = c • v := by
  obtain ⟨a,ha,c,hc,hu⟩ := h
  have he : a ∈ (project (F:=F)).ker := ha
  rw [project_ker] at he
  obtain ⟨t,rfl⟩ := he
  change (GeneralLinearGroup.scalar (Fin 4) (t ^ (1:ℤ))).val *ᵥ u = _ at hu
  rw [zpow_one,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_const_mulVec] at hu
  exact ⟨(t:F)⁻¹*c,mul_ne_zero (inv_ne_zero t.ne_zero) hc,by rw [←smul_smul,←hu,inv_smul_smul₀ t.ne_zero]⟩


theorem moves_four_point [CharZero F] {g : GroupFour F} {u v : Fin 4 → F}
    (h : MovesFour g u v) (x : Fin 20 → F) (hu : pointFour x u) :
    pointFour (g • x) v := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  have hx : (project a) • x = quadricVectorTransform x (a⁻¹).val.1.val (a⁻¹).val.2.val := by
    rw [←QuadricAdelicAction.smul_project,map_inv,inv_inv]
  rw [hx]
  apply quadric_transform
  change pointFour x ((a.val.2⁻¹).val *ᵥ v)
  rw [←inv_smul_smul₀ hc v,←ha,mulVec_smul,mulVec_mulVec,
    show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,one_mulVec]
  intro i
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,hu i,smul_zero,smul_zero]

theorem moves_four_nonzero {g : GroupFour F} {u v : Fin 4 → F} (h : MovesFour g u v)
    (hu : u ≠ 0) : v ≠ 0 := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  intro hv
  rw [hv,smul_zero] at ha
  apply hu
  rw [←one_mulVec u,←show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,
    ←mulVec_mulVec,ha,mulVec_zero]

theorem moves_four_exists (g : GroupFour F) (u : Fin 4 → F) :
    ∃ v, MovesFour g u v := by
  obtain ⟨a,rfl⟩ := project_surjective g
  exact ⟨_,a,rfl,1,one_ne_zero,(one_smul _ _).symm⟩

end SelmerRank.HigherSiegel
