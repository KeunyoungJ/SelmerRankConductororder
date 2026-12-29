import SelmerRank.HigherKramerChange
import SelmerRank.HigherKramerNorm
import SelmerRank.HigherHilbertExtension
import SelmerRank.HigherRamifiedPointMap

/-! A change of quadratic parameter by a square transports the point norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d e t : Fˣ)
    (h : ∀ z : F, z^2 ≠ d.val) (h' : ∀ z : F, z^2 ≠ e.val)
local notation "M" => QuadraticField d h
local notation "N" => QuadraticField e h'
local notation "i" => algebraMap F N
local notation "r" => quadraticRoot d h
local notation "s" => quadraticRoot e h'

omit [CharZero F] in
theorem kramer_lift_root (ht : d = t^2 * e) :
    (quadraticPolynomial d).eval₂ i (i t.val * s) = 0 := by
  rw [quadraticPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
    sub_eq_zero,mul_pow,quadraticRoot_sq,ht,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]

def kramerFieldMap (ht : d = t^2 * e) : M →ₐ[F] N :=
  { AdjoinRoot.lift i (i t.val * s) (kramer_lift_root d e t h' ht) with
    commutes' := fun x => by simp }

omit [CharZero F] in
theorem kramer_field_map_root (ht : d = t^2 * e) :
    kramerFieldMap d e t h h' ht r = i t.val * s :=
  AdjoinRoot.lift_root (kramer_lift_root d e t h' ht)

omit [CharZero F] in
theorem kramer_field_map_action (ht : d = t^2 * e) (σ : M ≃ₐ[F] M) (τ : N ≃ₐ[F] N)
    (hσ : σ ≠ 1) (hτ : τ ≠ 1) :
    (kramerFieldMap d e t h h' ht).comp σ.toAlgHom = τ.toAlgHom.comp (kramerFieldMap d e t h h' ht) := by
  apply AdjoinRoot.algHom_ext
  change kramerFieldMap d e t h h' ht (σ r) = τ (kramerFieldMap d e t h h' ht r)
  rw [quadraticRoot_aut_neg d h σ hσ,map_neg,kramer_field_map_root,map_mul,τ.commutes,
    quadraticRoot_aut_neg e h' τ hτ,mul_neg]

theorem kramer_field_norm (ht : d = t^2 * e) (W : WeierstrassCurve F)
    (P : (W⁄M).toAffine.Point) :
    ellipticNorm (L:=M) W P = ellipticNorm W
      (Affine.Point.map (W':=W.toAffine) (kramerFieldMap d e t h h' ht) P) := by
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  obtain ⟨τ,hτ⟩ := hilbert_nontrivial_aut e h'
  let g := kramerFieldMap d e t h h' ht
  apply finiteExtensionPointMap_injective (L:=N) W
  rw [ellipticNorm_map]
  have he := Affine.Point.map_baseChange (W':=W.toAffine) g (ellipticNorm (L:=M) W P)
  change Affine.Point.map (W':=W.toAffine) g (finiteExtensionPointMap _ _) = finiteExtensionPointMap _ _ at he
  rw [←he,ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank d h),
    quadratic_trace_pair W τ hτ (quadraticField_finrank e h'),map_add]
  unfold finiteExtensionGaloisMap
  rw [Affine.Point.map_map,Affine.Point.map_map]
  exact congrArg (fun x => Affine.Point.map (W':=W.toAffine) g P + Affine.Point.map (W':=W.toAffine) x P)
    (kramer_field_map_action d e t h h' ht σ τ hσ hτ)

theorem kramer_norm_surjective_scale (ht : d = t^2 * e) (W : WeierstrassCurve F)
    (hs : Function.Surjective (ellipticNorm (L:=N) W)) : Function.Surjective (ellipticNorm (L:=M) W) := by
  intro P
  obtain ⟨Q,hQ⟩ := hs P
  have he : e = (t⁻¹)^2 * d := by rw [ht,inv_pow,←mul_assoc,inv_mul_cancel,one_mul]
  exact ⟨_,(kramer_field_norm e d t⁻¹ h' h he W Q).symm.trans hQ⟩

end SelmerRank.HigherRecord

