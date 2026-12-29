import SelmerRank.HigherSwanCoordinates
import SelmerRank.HigherSwanPermutation

/-! The only possible nontrivial inertia involution on the three-torsion acts as negation. -/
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
theorem swan_no_fixed_involution (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2) (hW : W.IsIntegral O)
    (σ : I) (hs : σ^2 = 1)
    (P Q : (W⁄L).toAffine.Point) (hp : 3 • P = 0) (hq : 3 • Q = 0)
    (hp' : P ≠ 0) (hP : Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom P = P)
    (hQ : Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom Q ≠ Q) : False := by
  let f := Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom
  have hf (x : (W⁄L).toAffine.Point) : f (f x) = x := by
    unfold f
    rw [Affine.Point.map_map]
    have h : σ.val.toAlgHom.comp σ.val.toAlgHom = AlgHom.id F L := by
      apply AlgHom.ext
      intro a
      exact congrArg (fun i : I => i.val a) (by rw [←pow_two,hs] : σ*σ = 1)
    rw [h]
    cases x <;> rfl
  let U := Q - f Q
  have hu : U ≠ 0 := fun h => hQ (sub_eq_zero.mp h).symm
  have hu' : 3 • U = 0 := by
    rw [show U = Q - f Q from rfl,nsmul_sub,←map_nsmul,hq,map_zero,sub_self]
  have hU : f U = -U := by
    rw [show U = Q - f Q from rfl,map_sub,hf,neg_sub]
  have h₂ : U ≠ -U := by
    intro h
    apply hu
    have h₁ : U + U = 0 := by nth_rw 2 [h]; exact add_neg_cancel _
    rw [show (3:ℕ) = 2+1 from rfl,add_nsmul,two_nsmul,one_nsmul,h₁,zero_add] at hu'
    exact hu'
  have h₁ : P ≠ U := by
    intro e
    apply h₂
    rw [←hU,←e,hP]
  have h₃ : P ≠ -U := by
    intro e
    apply h₂
    rw [←hU,←neg_neg U,←e,map_neg,hP,e,neg_neg]
  obtain ⟨h₄,h₅⟩ := swan_flex_axes (W⁄L) P U hp hu' hp' hu h₁ h₃
  apply swan_inertia_swap v L W hv hW σ _ h₄ h₅
  intro i
  fin_cases i
  · exact Or.inl hP
  · exact Or.inr hU
  · left
    change f (P+U) = P-U
    rw [map_add,hP,hU,sub_eq_add_neg]
  · left
    change f (P-U) = P+U
    rw [map_sub,hP,hU,sub_neg_eq_add]


theorem swan_involution_neg (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.IsIntegral O) (σ : I) (hs : σ^2 = 1)
    (h : ∃ Q : (W⁄L).toAffine.Point, 3 • Q = 0 ∧
      Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom Q ≠ Q)
    (P : (W⁄L).toAffine.Point) (hp : 3 • P = 0) :
    Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom P = -P := by
  obtain ⟨Q,hq,hQ⟩ := h
  let f := Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom
  have hf : f (f P) = P := by
    unfold f
    rw [Affine.Point.map_map]
    have h' : σ.val.toAlgHom.comp σ.val.toAlgHom = AlgHom.id F L := by
      apply AlgHom.ext
      intro a
      exact congrArg (fun i : I => i.val a) (by rw [←pow_two,hs] : σ*σ = 1)
    rw [h']
    cases P <;> rfl
  apply eq_neg_of_add_eq_zero_left
  by_contra hn
  have h₁ : 3 • (f P + P) = 0 := by rw [nsmul_add,←map_nsmul,hp,map_zero,add_zero]
  have h₂ : f (f P + P) = f P + P := by rw [map_add,hf,add_comm]
  exact swan_no_fixed_involution v L W hv hW σ hs _ Q h₁ hq hn h₂ hQ


theorem swan_involution_unique (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.IsIntegral O) (σ ρ : I) (hs : σ^2 = 1) (hr : ρ^2 = 1)
    (hσ : ∃ Q : (W⁄L).toAffine.Point, 3 • Q = 0 ∧
      Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom Q ≠ Q)
    (hρ : ∃ Q : (W⁄L).toAffine.Point, 3 • Q = 0 ∧
      Affine.Point.map (W':=W.toAffine) ρ.val.toAlgHom Q ≠ Q) :
    ∀ P : (W⁄L).toAffine.Point, 3 • P = 0 →
      Affine.Point.map (W':=W.toAffine) (σ*ρ).val.toAlgHom P = P := by
  intro P hp
  rw [show (σ*ρ).val.toAlgHom = σ.val.toAlgHom.comp ρ.val.toAlgHom from rfl,←Affine.Point.map_map,
    swan_involution_neg v L W hv hW ρ hr hρ P hp,map_neg,
    swan_involution_neg v L W hv hW σ hs hσ P hp,neg_neg]

end SelmerRank.HigherRecord
