import SelmerRank.HigherKramerChord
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
variable (W : WeierstrassCurve k) [W.IsShortNF] [W.IsElliptic]
def residueTwistModel (d : k) : WeierstrassCurve k := ⟨0,0,0,d^2 * W.a₄,d^3 * W.a₆⟩

def residueTwistChange (s : L) (hs : s ≠ 0) : VariableChange L :=
  ⟨(Units.mk0 s hs)⁻¹,0,0,0⟩

omit [Fintype k] [W.IsElliptic] in
theorem residue_twist_model (d : k) (s : L) (hs : s ≠ 0) (he : s^2 = φ d) :
    residueTwistChange s hs • (W⁄L) = (residueTwistModel W d)⁄L := by
  ext1
  all_goals simp [residueTwistChange,residueTwistModel,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  · rw [←he,←pow_mul]; exact Or.inl rfl
  · rw [←he,←pow_mul]; exact Or.inl rfl

def residueTwistMap (d : k) (s : L) (hs : s ≠ 0) (he : s^2 = φ d) :
    ((residueTwistModel W d)⁄L).toAffine.Point ≃+ (W⁄L).toAffine.Point :=
  letI : (W⁄L).IsElliptic := by change (W.map φ).IsElliptic; infer_instance
  (Affine.Point.equivOfEq (residue_twist_model W d s hs he).symm).trans
    (Affine.Point.equivVariableChange (W⁄L) (residueTwistChange s hs))

theorem residue_twist_map_neg (d : k) (s : L) (hs : s ≠ 0) (he : s^2 = φ d)
    (hg : σ s = -s) (Q : ((residueTwistModel W d)⁄L).toAffine.Point) :
    residueTwistMap W d s hs he (Affine.Point.map (W':=(residueTwistModel W d).toAffine) σ Q) =
      -Affine.Point.map (W':=W.toAffine) σ (residueTwistMap W d s hs he Q) := by
  cases Q with
  | zero => change residueTwistMap W d s hs he (Affine.Point.map (W':=(residueTwistModel W d).toAffine) σ 0) = -Affine.Point.map (W':=W.toAffine) σ (residueTwistMap W d s hs he 0)
            rw [map_zero,map_zero,map_zero,neg_zero]
  | some x y h =>
    unfold residueTwistMap
    simp only [Affine.Point.map_some,AddEquiv.trans_apply,Affine.Point.equivOfEq_some,
      Affine.Point.equivVariableChange_some,Affine.Point.neg_some,Affine.Point.some.injEq]
    let : (W⁄L).IsShortNF := by constructor <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map]
    rw [shortPoint_negY]
    simp only [residueTwistChange,Units.val_inv_eq_inv_val,Units.val_mk0,mul_zero,zero_mul,add_zero,
      map_mul,map_pow,map_inv₀,hg,neg_sq,inv_neg]
    exact ⟨trivial,by ring⟩

theorem residue_twist_parameter (h₂ : (2:k) ≠ 0) :
    ∃ d : k, ∃ s : L, s ≠ 0 ∧ s^2 = φ d ∧ σ s = -s := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (F:=k) (fun he => h₂ (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [he])))
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (φ d) (by decide : 0 < 2)
  have hx : s ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hs
    have hn := (map_eq_zero φ).mp hs.symm
    exact hd ⟨0,by rw [hn,zero_mul]⟩
  have hy : (σ s)^2 = s^2 := by rw [←map_pow,hs,(σ).commutes]
  refine ⟨d,s,hx,hs,(sq_eq_sq_iff_eq_or_eq_neg.mp hy).resolve_left fun h => ?_⟩
  obtain ⟨t,ht⟩ := cubic_frobenius_fixed s h
  rw [←ht,←map_pow] at hs
  exact hd ⟨t,by rw [←pow_two]; exact (φ).injective hs.symm⟩

theorem residue_trace_geometric (h₂ : (2:k) ≠ 0) (P : W.toAffine.Point) :
    ∃ Q : (W⁄L).toAffine.Point, Q + Affine.Point.map (W':=W.toAffine) σ Q =
      Affine.Point.baseChange (W':=W.toAffine) k L P ∧
      Affine.Point.map (W':=W.toAffine) σ (Affine.Point.map (W':=W.toAffine) σ Q) = Q := by
  obtain ⟨d,s,hs,he,hg⟩ := residue_twist_parameter h₂
  let V := residueTwistModel W d
  let : V.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : (W⁄L).IsElliptic := by change (W.map φ).IsElliptic; infer_instance
  let : V.IsElliptic := by
    rw [isElliptic_iff]
    apply (isUnit_map_iff φ _).mp
    rw [←map_Δ]
    change IsUnit ((residueTwistModel W d)⁄L).Δ
    rw [←residue_twist_model W d s hs he]
    exact IsElliptic.isUnit
  let f := residueTwistMap W d s hs he
  let T := Affine.Point.baseChange (W':=W.toAffine) k L P
  let g := Affine.Point.map (W':=W.toAffine) σ
  obtain ⟨Q,hQ⟩ := kramer_lang_difference V h₂ (f.symm T)
  have ht : f Q + g (f Q) = T := by
    have h := congrArg f hQ
    rw [map_sub,f.apply_symm_apply] at h
    change f Q - residueTwistMap W d s hs he (Affine.Point.map (W':=(residueTwistModel W d).toAffine) σ Q) = T at h
    rw [residue_twist_map_neg W d s hs he hg,sub_neg_eq_add] at h
    exact h
  refine ⟨f Q,ht,?_⟩
  have hT : g T = T := Affine.Point.map_baseChange (W':=W.toAffine) σ P
  have hy := congrArg g ht
  rw [map_add,hT,←ht] at hy
  exact add_left_cancel (hy.trans (add_comm _ _))

end SelmerRank.HigherRecord

