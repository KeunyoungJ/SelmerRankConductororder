import SelmerRank.HigherKramerGeneralLang
import SelmerRank.HigherKramerResidue
import SelmerRank.StollVariableChange

/-! The Frobenius difference on the quadratic twist gives a preimage
for the Frobenius trace on the original residue curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L
variable (W : WeierstrassCurve k) [W.IsElliptic]
def generalResidueTwistModel (d : k) : WeierstrassCurve k := ⟨0,d * W.a₂,0,d^2 * W.a₄,d^3 * W.a₆⟩

omit [Fintype k] [W.IsElliptic] in
theorem general_residue_twist_model (ha : W.a₁=0) (hb : W.a₃=0) (d : k) (s : L) (hs : s ≠ 0) (he : s^2 = φ d) :
    residueTwistChange s hs • (W⁄L) = (generalResidueTwistModel W d)⁄L := by
  ext1
  all_goals simp [ha,hb,residueTwistChange,generalResidueTwistModel,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  · rw [←he]; exact Or.inl rfl
  · rw [←he,←pow_mul]; exact Or.inl rfl
  · rw [←he,←pow_mul]; exact Or.inl rfl

def generalResidueTwistMap (ha : W.a₁=0) (hb : W.a₃=0) (d : k) (s : L) (hs : s ≠ 0) (he : s^2 = φ d) :
    ((generalResidueTwistModel W d)⁄L).toAffine.Point ≃+ (W⁄L).toAffine.Point :=
  letI : (W⁄L).IsElliptic := by change (W.map φ).IsElliptic; infer_instance
  (Affine.Point.equivOfEq (general_residue_twist_model W ha hb d s hs he).symm).trans
    (Affine.Point.equivVariableChange (W⁄L) (residueTwistChange s hs))

theorem general_residue_twist_map_neg (ha : W.a₁=0) (hb : W.a₃=0) (d : k) (s : L) (hs : s ≠ 0) (he : s^2 = φ d)
    (hg : σ s = -s) (Q : ((generalResidueTwistModel W d)⁄L).toAffine.Point) :
    generalResidueTwistMap W ha hb d s hs he (Affine.Point.map (W':=(generalResidueTwistModel W d).toAffine) σ Q) =
      -Affine.Point.map (W':=W.toAffine) σ (generalResidueTwistMap W ha hb d s hs he Q) := by
  cases Q with
  | zero => change generalResidueTwistMap W ha hb d s hs he (Affine.Point.map (W':=(generalResidueTwistModel W d).toAffine) σ 0) = -Affine.Point.map (W':=W.toAffine) σ (generalResidueTwistMap W ha hb d s hs he 0)
            rw [map_zero,map_zero,map_zero,neg_zero]
  | some x y h =>
    unfold generalResidueTwistMap
    simp only [Affine.Point.map_some,AddEquiv.trans_apply,Affine.Point.equivOfEq_some,
      Affine.Point.equivVariableChange_some,Affine.Point.neg_some,Affine.Point.some.injEq]
    simp only [Affine.negY,ha,hb,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_zero,sub_zero,residueTwistChange,Units.val_inv_eq_inv_val,Units.val_mk0,mul_zero,zero_mul,add_zero,
      map_mul,map_pow,map_inv₀,hg,neg_sq,inv_neg]
    exact ⟨trivial,by ring⟩

theorem general_residue_trace_geometric (ha : W.a₁=0) (hb : W.a₃=0) (h₂ : (2:k) ≠ 0) (P : W.toAffine.Point) :
    ∃ Q : (W⁄L).toAffine.Point, Q + Affine.Point.map (W':=W.toAffine) σ Q =
      Affine.Point.baseChange (W':=W.toAffine) k L P ∧
      Affine.Point.map (W':=W.toAffine) σ (Affine.Point.map (W':=W.toAffine) σ Q) = Q := by
  obtain ⟨d,s,hs,he,hg⟩ := residue_twist_parameter h₂
  let V := generalResidueTwistModel W d

  let : (W⁄L).IsElliptic := by change (W.map φ).IsElliptic; infer_instance
  let : V.IsElliptic := by
    rw [isElliptic_iff]
    apply (isUnit_map_iff φ _).mp
    rw [←map_Δ]
    change IsUnit ((generalResidueTwistModel W d)⁄L).Δ
    rw [←general_residue_twist_model W ha hb d s hs he]
    exact IsElliptic.isUnit
  let f := generalResidueTwistMap W ha hb d s hs he
  let T := Affine.Point.baseChange (W':=W.toAffine) k L P
  let g := Affine.Point.map (W':=W.toAffine) σ
  obtain ⟨Q,hQ⟩ := kramer_general_lang_difference V rfl rfl h₂ (f.symm T)
  have ht : f Q + g (f Q) = T := by
    have h := congrArg f hQ
    rw [map_sub,f.apply_symm_apply] at h
    change f Q - generalResidueTwistMap W ha hb d s hs he (Affine.Point.map (W':=(generalResidueTwistModel W d).toAffine) σ Q) = T at h
    rw [general_residue_twist_map_neg W ha hb d s hs he hg,sub_neg_eq_add] at h
    exact h
  refine ⟨f Q,ht,?_⟩
  have hT : g T = T := Affine.Point.map_baseChange (W':=W.toAffine) σ P
  have hy := congrArg g ht
  rw [map_add,hT,←ht] at hy
  exact add_left_cancel (hy.trans (add_comm _ _))

end SelmerRank.HigherRecord


