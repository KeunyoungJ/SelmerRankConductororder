import SelmerRank.HigherSwanInvolution

/-! Variable changes over the completion commute with the action on the division field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
attribute [local instance] swanDecidable

omit [FiniteDimensional (LocalField v) L] in
theorem swan_change_points (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    ∃ e : ((C • W)⁄L).toAffine.Point ≃+ (W⁄L).toAffine.Point,
      ∀ (σ : I) (P : ((C • W)⁄L).toAffine.Point),
        Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (e P) =
          e (Affine.Point.map (W':=(C • W).toAffine) σ.val.toAlgHom P) := by
  let D := C.baseChange L
  let U := W⁄L
  let : U.IsElliptic := inferInstanceAs (W.map (algebraMap F L)).IsElliptic
  let V := (C • W)⁄L
  have h : D • U = V := map_variableChange W C (algebraMap F L)
  let e := (Affine.Point.equivOfEq h.symm).trans (Affine.Point.equivVariableChange U D)
  refine ⟨e,?_⟩
  intro σ P
  cases P with
  | zero => exact (congrArg (Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom) (map_zero e)).trans (map_zero e).symm
  | some x y hx =>
    change Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (e (.some x y hx)) =
      e (Affine.Point.map (W':=(C • W).toAffine) σ.val.toAlgHom (.some x y hx))
    simp only [e,AddEquiv.trans_apply,Affine.Point.map_some,Affine.Point.equivOfEq_some,
      Affine.Point.equivVariableChange_some,Affine.Point.some.injEq]
    have h₁ : σ.val D.u.val = D.u.val := σ.val.commutes _
    have h₂ : σ.val D.r = D.r := σ.val.commutes _
    have h₃ : σ.val D.s = D.s := σ.val.commutes _
    have h₄ : σ.val D.t = D.t := σ.val.commutes _
    simp only [AlgEquiv.coe_toAlgHom,map_add,map_mul,map_pow,h₁,h₂,h₃,h₄,eq_self,and_self]


omit [FiniteDimensional (LocalField v) L] in
theorem swan_changed_torsion (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F)
    (σ : I) (P : (W⁄L).toAffine.Point) (hp : 3 • P = 0) :
    ∃ Q : ((C • W)⁄L).toAffine.Point, 3 • Q = 0 ∧
      (Affine.Point.map (W':=(C • W).toAffine) σ.val.toAlgHom Q = Q ↔
        Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom P = P) := by
  obtain ⟨e,he⟩ := swan_change_points v L W C
  obtain ⟨Q,rfl⟩ := e.surjective P
  refine ⟨Q,e.injective (by rw [map_nsmul,hp,map_zero]),?_⟩
  rw [he]
  exact e.injective.eq_iff.symm

theorem swan_neg_any (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (σ : I) (hs : σ^2 = 1)
    (h : ∃ Q : (W⁄L).toAffine.Point, 3 • Q = 0 ∧
      Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom Q ≠ Q)
    (P : (W⁄L).toAffine.Point) (hp : 3 • P = 0) :
    Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom P = -P := by
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hW)
  obtain ⟨C,hC⟩ := W.exists_isIntegral O
  obtain ⟨e,he⟩ := swan_change_points v L W C
  obtain ⟨Q,hq,hQ⟩ := h
  obtain ⟨R,hR,hr⟩ := swan_changed_torsion v L W C σ Q hq
  obtain ⟨T,rfl⟩ := e.surjective P
  have ht : 3 • T = 0 := e.injective (by rw [map_nsmul,hp,map_zero])
  rw [he,swan_involution_neg v L _ hv hC σ hs ⟨R,hR,mt hr.mp hQ⟩ T ht,map_neg]


omit [FiniteDimensional (LocalField v) L] in
theorem swan_involution_action (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (σ : lowerSubgroup v (localDivisionField v W) 0)
    (hs : σ^2 = 1) (hσ : σ ≠ 1) (P : (W⁄(localDivisionField v W)).toAffine.Point)
    (hp : 3 • P = 0) : Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom P = -P := by
  let : FiniteDimensional F (localDivisionField v W) := local_division_field_finite v W hW
  refine swan_neg_any v (localDivisionField v W) W hv hW σ hs ?_ P hp
  by_contra hn
  push Not at hn
  apply hσ
  apply Subtype.ext
  apply local_torsion_action_fixed v W
  rw [auxiliaryPrime,ite_eq_left hv]
  intro x hx
  apply hn x
  convert hx using 1
  congr 9; exact Subsingleton.elim _ _

omit [FiniteDimensional (LocalField v) L] in
theorem swan_involution_single (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (σ ρ : lowerSubgroup v (localDivisionField v W) 0)
    (hs : σ^2 = 1) (hσ : σ ≠ 1) (hr : ρ^2 = 1) (hρ : ρ ≠ 1) : σ = ρ := by
  have e : σ * ρ = 1 := by
    apply Subtype.ext
    apply local_torsion_action_fixed v W
    rw [auxiliaryPrime,ite_eq_left hv]
    intro x hx
    have hx' : 3 • x = 0 := by convert hx using 1; congr 9; exact Subsingleton.elim _ _
    have h : Affine.Point.map (W':=W.toAffine) (σ*ρ).val.toAlgHom x = x := by
      rw [show (σ*ρ).val.toAlgHom = σ.val.toAlgHom.comp ρ.val.toAlgHom from rfl,
        ←Affine.Point.map_map,swan_involution_action v W hv hW ρ hr hρ x hx',map_neg,
        swan_involution_action v W hv hW σ hs hσ x hx',neg_neg]
    convert h using 1
    all_goals congr 9
    all_goals exact Subsingleton.elim _ _
  exact (eq_inv_of_mul_eq_one_left e).trans (inv_eq_of_mul_eq_one_left (by rw [←pow_two,hr]))

end SelmerRank.HigherRecord
