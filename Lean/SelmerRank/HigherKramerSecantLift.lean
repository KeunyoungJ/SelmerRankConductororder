import SelmerRank.HigherKramerNorm
import SelmerRank.HigherKramerResidueCoordinate

/-! Lift the secant abscissa through a point whose two conjugates
have distinct reductions. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerSecantLiftChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable (a : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ a.val)
local notation "L" => QuadraticField a h
local notation "i" => algebraMap F L
variable (B : ValuationSubring (QuadraticField a h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField a h)) = LocalIntegers v)
local notation "f" => kramerIntegralMap v a h B hB
local notation "g" => kramerResidueMap v a h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "T" => IsLocalRing.ResidueField B

include hB in
theorem kramer_secant_lift (W : WeierstrassCurve F) [W.IsShortNF]
    (σ : L ≃ₐ[F] L) (hσ : σ ≠ 1) (x y z u : B)
    (hz : σ (x:L) = z.val) (hu : σ (y:L) = u.val)
    (hxy : (W⁄L).toAffine.Nonsingular x.val y.val)
    (hne : ψ x ≠ ψ z) :
    ∃ b : A, ∃ c : F, ∃ hbc : W.toAffine.Nonsingular b.val c,
      ellipticNorm W (.some _ _ hxy) = .some b.val c hbc ∧
      g (φ b) = ((ψ y-ψ u)/(ψ x-ψ z))^2-ψ x-ψ z := by
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let P := Affine.Point.some (x:L) (y:L) hxy
  let N := ellipticNorm W P
  have hs : V.toAffine.Nonsingular (σ x.val) (σ y.val) :=
    (Affine.baseChange_nonsingular W.toAffine σ.toAlgHom.injective x.val y.val).mpr hxy
  have hx : x.val ≠ σ x.val := fun he => hne (congrArg ψ (Subtype.ext (he.trans hz)))
  have hN : finiteExtensionPointMap W N = P + Affine.Point.some _ _ hs := by
    unfold N
    rw [ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank a h)]
    rfl
  obtain ⟨_,he⟩ := shortPoint_add_formula V _ _ _ _ hxy hs hx
  rw [show P = Affine.Point.some _ _ hxy from rfl,he] at hN
  cases hN' : N with
  | zero =>
    rw [hN'] at hN
    exact (Affine.Point.some_ne_zero _ hN.symm).elim
  | some b c hbc =>
    rw [hN'] at hN
    have hb : i b = ((y:L)-σ y.val)^2 / ((x:L)-σ x.val)^2-x.val-σ x.val := by
      rw [←div_pow]
      exact (Affine.Point.some.inj hN).1
    have h₁ : IsUnit (x-z) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      (by rw [map_sub]; exact sub_ne_zero.mpr hne)
    obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp h₁
    have hq' : (q:L) = (x.val-z.val)⁻¹ := by
      have hh := congrArg B.subtype hq
      rw [map_mul,map_sub,map_one] at hh
      exact (eq_inv_of_mul_eq_one_right hh)
    let m := ((y-u)*q)^2-x-z
    have hm : i b = m.val := by
      rw [hb,hz,hu,←div_pow,div_eq_mul_inv,←hq']
      rfl
    have hB' : b ∈ A := by
      rw [←hB]
      change i b ∈ B
      rw [hm]
      exact m.property
    let b' : A := ⟨b,hB'⟩
    refine ⟨b',c,hbc,hN',?_⟩
    have hm' : f b' = m := Subtype.ext hm
    change ψ (f b') = _
    rw [hm',show m = ((y-u)*q)^2-x-z from rfl,map_sub,map_sub,map_pow,map_mul,map_sub]
    have hq'' := congrArg ψ hq
    rw [map_mul,map_sub,map_one] at hq''
    rw [eq_inv_of_mul_eq_one_right hq'',div_eq_mul_inv]

end SelmerRank.HigherRecord

