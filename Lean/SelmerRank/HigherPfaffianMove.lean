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
open PfaffianWeilGroup HigherLocalModels
attribute [local instance] PfaffianAdelicAction.action
variable {F E : Type} [Field F] [Field E]

def MovesFive (g : GroupFive F) (u v : Fin 5 → F) : Prop :=
  ∃ a : Kernel F, project a = g ∧ ∃ c : F, c ≠ 0 ∧ a.val.2.val *ᵥ u = c • v

theorem moves_five_mul {g h : GroupFive F} {u v w : Fin 5 → F}
    (hg : MovesFive g v w) (hh : MovesFive h u v) : MovesFive (g*h) u w := by
  obtain ⟨a,rfl,c,hc,ha⟩ := hg
  obtain ⟨b,rfl,d,hd,hb⟩ := hh
  refine ⟨a*b,map_mul _ _ _,d*c,mul_ne_zero hd hc,?_⟩
  change (a.val.2.val * b.val.2.val) *ᵥ u = _
  rw [←mulVec_mulVec,hb,mulVec_smul,ha,smul_smul]

theorem moves_five_inv {g : GroupFive F} {u v : Fin 5 → F}
    (h : MovesFive g u v) : MovesFive g⁻¹ v u := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  refine ⟨a⁻¹,map_inv _ _,c⁻¹,inv_ne_zero hc,?_⟩
  change (a.val.2⁻¹).val *ᵥ v = _
  rw [←inv_smul_smul₀ hc v,←ha,mulVec_smul,mulVec_mulVec,
    show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,one_mulVec]

theorem moves_five_map (φ : F →+* E) {g : GroupFive F} {u v : Fin 5 → F}
    (h : MovesFive g u v) : MovesFive (liftGroup φ g) (φ ∘ u) (φ ∘ v) := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  refine ⟨liftKernel φ a,rfl,φ c,(map_ne_zero φ).mpr hc,?_⟩
  funext i
  change (a.val.2.val.map φ *ᵥ (φ ∘ u)) i = φ c * φ (v i)
  rw [←φ.map_mulVec,ha]
  exact map_mul φ _ _

theorem moves_five_one {u v : Fin 5 → F} (h : MovesFive 1 u v) :
    ∃ c : F, c ≠ 0 ∧ u = c • v := by
  obtain ⟨a,ha,c,hc,hu⟩ := h
  have he : a ∈ (project (F:=F)).ker := ha
  rw [project_ker] at he
  obtain ⟨t,rfl⟩ := he
  change (GeneralLinearGroup.scalar (Fin 5) (t ^ (-2:ℤ))).val *ᵥ u = _ at hu
  rw [WeilPairAction.scalar_neg_two,Matrix.smul_mulVec,one_mulVec] at hu
  have ht := pow_ne_zero 2 (inv_ne_zero t.ne_zero)
  exact ⟨_,mul_ne_zero (inv_ne_zero ht) hc,by rw [←smul_smul,←hu,inv_smul_smul₀ ht]⟩


theorem moves_five_point [CharZero F] {g : GroupFive F} {u v : Fin 5 → F}
    (h : MovesFive g u v) (x : Fin 50 → F) (hu : pointFive x u) :
    pointFive (g • x) v := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  have hx : (project a) • x = pfaffianVectorTransform x (a⁻¹).val.2.val (a⁻¹).val.1.val := by
    rw [←PfaffianAdelicAction.smul_project,map_inv,inv_inv]
  rw [hx]
  apply pfaffian_transform
  change pointFive x ((a.val.2⁻¹).val *ᵥ v)
  rw [←inv_smul_smul₀ hc v,←ha,mulVec_smul,mulVec_mulVec,
    show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,one_mulVec]
  unfold pointFive pfaffianCurvePoint at hu ⊢
  have he : pfaffianEvaluation (pfaffianCoordinateModel x) (c⁻¹ • u) =
      c⁻¹ • pfaffianEvaluation (pfaffianCoordinateModel x) u := by
    simp only [pfaffianEvaluation,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [he]
  simp only [Matrix.smul_apply,smul_eq_mul,pfaffianFour] at hu ⊢
  rcases hu with ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨by linear_combination (c⁻¹)^2*h₁,by linear_combination (c⁻¹)^2*h₂,
    by linear_combination (c⁻¹)^2*h₃,by linear_combination (c⁻¹)^2*h₄,
    by linear_combination (c⁻¹)^2*h₅⟩

theorem moves_five_nonzero {g : GroupFive F} {u v : Fin 5 → F} (h : MovesFive g u v)
    (hu : u ≠ 0) : v ≠ 0 := by
  obtain ⟨a,rfl,c,hc,ha⟩ := h
  intro hv
  rw [hv,smul_zero] at ha
  apply hu
  rw [←one_mulVec u,←show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,
    ←mulVec_mulVec,ha,mulVec_zero]

theorem moves_five_exists (g : GroupFive F) (u : Fin 5 → F) :
    ∃ v, MovesFive g u v := by
  obtain ⟨a,rfl⟩ := project_surjective g
  exact ⟨_,a,rfl,1,one_ne_zero,(one_smul _ _).symm⟩

end SelmerRank.HigherSiegel
