import SelmerRank.HigherKramerChord
import SelmerRank.HigherPfaffianPoints
import SelmerRank.HigherCubicFrobenius

/-! Lang's equation for the residue curve, expressed in the five
coordinates of the short section. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {k M : Type} [Field k] [Fintype k] [Field M] [Algebra k M] [IsAlgClosure k M]
local notation "L" => AlgebraicClosure k
local notation "σ" => FiniteField.frobeniusAlgHom k M
local notation "τ" => FiniteField.frobeniusAlgHom k (AlgebraicClosure k)

theorem unit_lang_difference (W : WeierstrassCurve k) [W.IsShortNF] [W.IsElliptic]
    (h₂ : (2:k) ≠ 0) (T : (W⁄M).toAffine.Point) :
    ∃ Q : (W⁄M).toAffine.Point, Q - Affine.Point.map (W':=W.toAffine) σ Q = T := by
  let e := IsAlgClosure.equiv k M L
  obtain ⟨P,hP⟩ := kramer_lang_difference W h₂ (Affine.Point.map (W':=W.toAffine) e.toAlgHom T)
  refine ⟨Affine.Point.map (W':=W.toAffine) e.symm.toAlgHom P,?_⟩
  let Q := Affine.Point.map (W':=W.toAffine) e.symm.toAlgHom P
  have he : Affine.Point.map (W':=W.toAffine) e.toAlgHom Q = P := by
    unfold Q
    rw [Affine.Point.map_map,show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k L by
      ext x; exact e.apply_symm_apply x]
    cases P <;> rfl
  have hσ : e.toAlgHom.comp σ = (τ).comp e.toAlgHom := by
    ext x
    exact map_pow e x _
  apply (Affine.Point.map_injective (W':=W.toAffine) e.toAlgHom)
  change Affine.Point.map (W':=W.toAffine) e.toAlgHom (Q - _) = _
  rw [map_sub,he,Affine.Point.map_map,hσ,←Affine.Point.map_map,he,hP]

theorem unit_lang_coordinates (W : WeierstrassCurve k) [W.IsShortNF] [W.IsElliptic]
    (h₂ : (2:k) ≠ 0) (T : (W⁄M).toAffine.Point) :
    ∃ Q : (W⁄M).toAffine.Point,
      pfaffianPoint (W⁄M) (Q - T) = σ ∘ pfaffianPoint (W⁄M) Q := by
  obtain ⟨Q,hQ⟩ := unit_lang_difference W h₂ T
  refine ⟨Q,?_⟩
  rw [←hQ,sub_sub_cancel]
  cases Q <;> funext i <;> fin_cases i <;> simp [pfaffianPoint,Affine.Point.map,mul_pow,pow_right_comm]


theorem unit_frobenius_fixed (x : M) (hx : σ x = x) : ∃ y : k, algebraMap k M y = x := by
  let e := IsAlgClosure.equiv k M L
  have h : τ (e x) = e x := by
    rw [← hx]
    change (e (x ^ Fintype.card k)) ^ Fintype.card k = e (x ^ Fintype.card k)
    rw [show x ^ Fintype.card k = x from hx,← map_pow,show x ^ Fintype.card k = x from hx]
  obtain ⟨y,hy⟩ := cubic_frobenius_fixed _ h
  exact ⟨y,e.injective ((e.commutes y).trans hy)⟩


theorem unit_projective_descent (u : Fin 5 → M) (hu : u ≠ 0)
    (h : ∀ i j, σ (u i) * u j = σ (u j) * u i) :
    ∃ (v : Fin 5 → k) (t : M), v ≠ 0 ∧ t ≠ 0 ∧ algebraMap k M ∘ v = t • u := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  change u j ≠ 0 at hj
  have he (i : Fin 5) : σ (u i / u j) = u i / u j := by
    rw [map_div₀,div_eq_div_iff ((map_ne_zero (σ)).mpr hj) hj]
    rw [h i j,mul_comm]
  choose v hv using fun i => unit_frobenius_fixed _ (he i)
  refine ⟨v,(u j)⁻¹,?_,inv_ne_zero hj,?_⟩
  · intro hz
    have h' := hv j
    rw [hz,Pi.zero_apply,map_zero,div_self hj] at h'
    exact zero_ne_one h'
  · funext i
    rw [Function.comp_apply,hv,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

end SelmerRank.HigherRecord
