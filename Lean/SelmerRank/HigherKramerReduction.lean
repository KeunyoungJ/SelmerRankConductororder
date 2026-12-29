import SelmerRank.HigherKramerPoint

/-! Compatibility of reduction with both the base map and the quadratic
automorphism, retaining the enlarged residue field. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerReduceChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
local notation "L" => QuadraticField d h
variable (B : ValuationSubring (QuadraticField d h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField d h)) = LocalIntegers v)
local notation "T" => IsLocalRing.ResidueField B
local notation "g" => kramerResidueMap v d h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "f" => kramerIntegralMap v d h B hB

variable (W : WeierstrassCurve (LocalIntegers v)) [W.IsElliptic]
local notation "U" => W.map (ValuationSubring.subtype (LocalIntegers v))
local notation "V" => W.map φ

def kramerResidueEquiv :
    letI := (g).toAlgebra
    (V⁄T).toAffine.Point ≃+ ((W.map (f)).map ψ).toAffine.Point :=
  letI := (g).toAlgebra
  Affine.Point.equivOfEq (by
    rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    exact congrArg (W.map ·) (RingHom.ext fun _ => rfl))

def kramerReduction :
    letI := (g).toAlgebra
    (U⁄L).toAffine.Point →+ (V⁄T).toAffine.Point :=
  letI := (g).toAlgebra
  (kramerResidueEquiv v d h B hB W).symm.toAddMonoidHom.comp
    (({toFun := pointReduction B (W.map (f)),map_zero' := rfl,map_add' := reduction_add B (W.map (f))} :
      ((W.map (f)).map B.subtype).toAffine.Point →+ ((W.map (f)).map ψ).toAffine.Point).comp
        (liftedPointEquiv A B (f) W (fun _ => rfl)).toAddMonoidHom)

theorem kramer_reduction_base (P : (U).toAffine.Point) :
    letI := (g).toAlgebra
    kramerReduction v d h B hB W (finiteExtensionPointMap U P) = finiteExtensionPointMap V (pointReduction A W P) := by
  let := (g).toAlgebra
  apply (kramerResidueEquiv v d h B hB W).injective
  change (kramerResidueEquiv v d h B hB W) ((kramerResidueEquiv v d h B hB W).symm
    (pointReduction B (W.map (f)) (liftedPointEquiv A B (f) W (fun _ => rfl) (finiteExtensionPointMap U P)))) = _
  rw [AddEquiv.apply_symm_apply]
  exact lifted_point_reduction A B (f) (g) W (fun _ => rfl) (fun _ => rfl) hB P

theorem kramer_reduction_action (σ : L ≃ₐ[F] L) (ht : ∀ x : L, σ x ∈ B ↔ x ∈ B)
    (Q : (U⁄L).toAffine.Point) :
    letI := (g).toAlgebra
    kramerReduction v d h B hB W (finiteExtensionGaloisMap U σ Q) =
      finiteExtensionGaloisMap V (kramerResidueAut v d h B hB σ ht) (kramerReduction v d h B hB W Q) := by
  let := (g).toAlgebra
  let e := kramerResidueEquiv v d h B hB W
  let j := liftedPointEquiv A B (f) W (fun _ => rfl)
  let τ := kramerResidueAut v d h B hB σ ht
  let R := pointReduction B (W.map (f))
  cases Q with
  | zero =>
    change kramerReduction v d h B hB W (finiteExtensionGaloisMap U σ 0) =
      finiteExtensionGaloisMap V τ (kramerReduction v d h B hB W 0)
    rw [map_zero,map_zero,map_zero]
  | some x y hxy =>
    change e.symm (R (j (finiteExtensionGaloisMap U σ (.some x y hxy)))) =
      finiteExtensionGaloisMap V τ (e.symm (R (j (.some x y hxy))))
    unfold finiteExtensionGaloisMap
    unfold j R
    erw [Affine.Point.map_some]
    unfold liftedPointEquiv
    erw [Affine.Point.equivOfEq_some]
    by_cases hxy' : x ∈ B ∧ y ∈ B
    · obtain ⟨_,h₁⟩ := pointReduction_some_integral B (W.map (f)) _ ((ht _).mpr hxy'.1) ((ht _).mpr hxy'.2)
      obtain ⟨_,h₂⟩ := pointReduction_some_integral B (W.map (f)) _ hxy'.1 hxy'.2
      erw [h₁,h₂]
      have hE : ((W.map (f)).map ψ) = (V⁄T) := by
        rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
        exact congrArg (W.map ·) (RingHom.ext fun _ => rfl)
      have hE' : e.symm = Affine.Point.equivOfEq hE := rfl
      rw [hE']
      erw [Affine.Point.equivOfEq_some]
    · have hx' : ¬(σ x ∈ B ∧ σ y ∈ B) := by simpa [ht] using hxy'
      erw [pointReduction_some_nonintegral B (W.map (f)) _ hxy',pointReduction_some_nonintegral B (W.map (f)) _ hx']
      rw [map_zero,map_zero]
    all_goals exact hxy

end SelmerRank.HigherRecord

