import SelmerRank.HigherKramerNorm
import SelmerRank.HigherShortIntegral
import SelmerRank.HigherKramerLocal
import SelmerRank.HigherRootGood
import SelmerRank.HigherHilbertUnit

/-! The unramified good-reduction instance of the local norm parity
formula away from six, for integral short equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v
local instance kramerUnramifiedChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_norm_zero (d : Fˣ) (h : ∀ x : F, x^2 ≠ d.val)
    (W : WeierstrassCurve F) (he : Function.Surjective (ellipticNorm (L:=QuadraticField d h) W)) :
    quadraticNormDimension d h W = 0 := by
  let : Unique (quadraticNormQuotient d h W) := ⟨⟨0⟩,fun x => by
    induction x using QuotientAddGroup.induction_on with
    | _ P =>
      exact (QuotientAddGroup.eq_zero_iff P).mpr (he P)⟩
  exact quadratic_dimension_of_card d h W 0 (by rw [Nat.card_unique,pow_zero])

theorem kramer_good_norm_zero (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Fˣ)
    (h : ∀ x : F, x^2 ≠ d.val) (a : A) (ha : (a:F) = d.val) (hn : ¬ IsSquare (φ a))
    (p : A × A) (hg : w (localEquation v p).Δ = 1) :
    quadraticNormDimension d h (localEquation v p) = 0 := by
  let W : WeierstrassCurve A := ⟨0,0,0,p.1,p.2⟩
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := good_short_model v p hg
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=QuadraticField d h) A
  exact kramer_norm_zero v d h _ (kramer_norm_surjective v d h B hB W hv a ha hn)

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
theorem kramer_unit_root (W : WeierstrassCurve F) (h : W.IsIntegral A) (hu : w W.Δ = 1) :
    R.bit v W = 0 := by
  let := h
  have hW : W.Δ ≠ 0 := by intro he; rw [he,map_zero] at hu; exact zero_ne_one hu
  have hm : W.IsMinimal A := by
    refine ⟨⟨by simpa only [one_smul] using h,?_⟩⟩
    intro C hc _
    let := hc
    change (valuation_Δ_aux A (C • W)).val ≤ (valuation_Δ_aux A (1 • W)).val
    rw [one_smul,valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,
      (localValuation_eq_one_iff v _).mp hu]
    exact (localValuation_le_one_iff v _).mp (local_integral_discriminant v _ hc)
  exact R.good v W hW ((local_good_iff_zero v hC W hW 1 (by rwa [one_smul])).mpr (by rwa [one_smul]))

theorem kramer_unit_twist (d : Fˣ) (hu : w d.val = 1) (p : A × A)
    (hg : w (localEquation v p).Δ = 1) :
    R.bit v (localShortTwist (p.1:F) (p.2:F) d) = 0 := by
  let M := localShortTwist (p.1:F) (p.2:F) d
  apply kramer_unit_root v R M
  · apply local_integral_of_coefficients v
    have h₁ := local_integral_coefficients v _ (localEquation_integral v p)
    refine ⟨by simp [M,localShortTwist,localShort],by simp [M,localShortTwist,localShort],
      by simp [M,localShortTwist,localShort],?_,?_⟩
    · change w (d.val^2 * (p.1:F)) ≤ 1
      rw [map_mul,map_pow,hu,one_pow,one_mul]
      exact h₁.2.2.2.1
    · change w (d.val^3 * (p.2:F)) ≤ 1
      rw [map_mul,map_pow,hu,one_pow,one_mul]
      exact h₁.2.2.2.2
  · have he : M.Δ = d.val^6 * (localEquation v p).Δ := by
      simp [M,localShortTwist,localShort,localEquation,WeierstrassCurve.Δ,
        WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
      ring
    rw [he,map_mul,map_pow,hu,one_pow,one_mul,hg]

theorem kramer_good_unramified (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Fˣ)
    (h : ∀ x : F, x^2 ≠ d.val) (a : A) (ha : (a:F) = d.val) (hn : ¬ IsSquare (φ a))
    (p : A × A) (hg : w (localEquation v p).Δ = 1) (hd : (localShort (p.1:F) (p.2:F)).Δ ≠ 0) :
    (quadraticNormDimension d h (localShort (p.1:F) (p.2:F)) : ZMod 2) =
      R.bit v (localShortTwist (p.1:F) (p.2:F) d) + R.bit v (localShort (p.1:F) (p.2:F)) +
        normBit d (-1 * Units.mk0 _ hd) := by
  have hu : w d.val = 1 := by
    rw [←ha]
    exact (localResidue_nonzero_iff_valuation_one v a).mp (fun he => hn ⟨0,by rw [he,zero_mul]⟩)
  have h₁ := kramer_good_norm_zero v hv d h a ha hn p hg
  have h₂ := kramer_unit_root v R _ (localEquation_integral v p) hg
  have h₃ := kramer_unit_twist v R d hu p hg
  have h₄ : normBit d (-1 * Units.mk0 _ hd) = 0 := by
    apply (normBit_eq_zero _ _).mpr
    apply hilbert_unit_norm v hv d _ hu
    rw [Units.val_mul,Units.val_neg,Units.val_one,Units.val_mk0,neg_mul,one_mul,(w).map_neg]
    exact hg
  rw [h₃,h₄]
  change (quadraticNormDimension d h (localEquation v p):ZMod 2) = 0 + R.bit v (localEquation v p) + 0
  rw [h₂,h₁]
  simp

end SelmerRank.HigherRecord

