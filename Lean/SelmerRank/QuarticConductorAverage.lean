import SelmerRank.QuarticConductorSelected

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) (c : ℕ)
    (hc : quarticConductorPrecision a hC hS hP ≤ c)
include hc

/-- The discrepancy constant is uniform in the strict conductor bound X. -/
theorem quarticConductor_comparison (hBW : BarroeroWidmerProjectionInput) (B δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2) :
    let S := quarticWeightExceptionalPlaces a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (g : QuarticArchGroup K) (ρ : ℝ), 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      quarticArchGrowth g B Z ρ →
      ENNReal.ofReal |quarticBodySigned hC X a Z (zero_lt_one.trans_le hZ) (fun _ => 1) q g -
        quarticBodyCylinderMain a S c quarticConductorCutGraph (fun _ => 1)
          (quarticConductorParameter a hC c X) (Z^δ) Z (zero_lt_one.trans_le hZ) q g| ≤
          ENNReal.ofReal (quarticBodyExceptionMass a Z (zero_lt_one.trans_le hZ) q g) +
            (∑ x ∈ quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g,
              quarticBodyPointError a c quarticConductorCutGraph (fun _ => 1)
                (quarticConductorParameter a hC c X) (Z^δ) q x) + ENNReal.ofReal (C*Z^(5/6-quarticLatticeSaving K/2)) := by
  intro S
  obtain ⟨C,hC',h⟩ := quarticBodyTruncated_discrepancy a S c quarticConductorCutGraph hBW
    ((quarticConductorPrecision_ge a hC hS hP).trans hc) quarticConductorCutGraph_definable B δ hd hsmall
  refine ⟨C,hC',?_⟩
  intro X q Z hZ g ρ hρ hs hg
  let u : QuarticBodyLabels K c → ℝ := fun _ => 1
  let t := quarticConductorParameter a hC c X
  have hu (l) : |u l| ≤ 1 := by simp [u]
  have hm := quarticBodyTestMatches_conductor a hC hS hP c hc X Z (zero_lt_one.trans_le hZ) q g
  let hp := zero_lt_one.trans_le hZ
  let b := quarticBodySum a Z hp q g (quarticBodyTruncated a S c quarticConductorCutGraph u t (Z^δ) q)
  let f := quarticBodySum a Z hp q g (quarticBodyFull a c quarticConductorCutGraph u t q)
  apply (ENNReal.ofReal_le_ofReal (abs_sub_le _ b _)).trans
  apply ENNReal.ofReal_add_le.trans
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (h q Z hZ g ρ hρ hs hg u t hu))
  apply (ENNReal.ofReal_le_ofReal (abs_sub_le _ f _)).trans
  apply ENNReal.ofReal_add_le.trans
  exact add_le_add (ENNReal.ofReal_le_ofReal
    (quarticBodySigned_exception a c quarticConductorCutGraph u t hC X (fun _ => 1) Z hp q g (quarticDefaultRecordPrimeSet a) hu hm))
      (quarticBodyTruncated_error_majorant a c quarticConductorCutGraph u t (Z^δ) Z hp q g)

theorem quarticConductor_average (hBW : BarroeroWidmerProjectionInput) (B δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2) :
    let S := quarticWeightExceptionalPlaces a
    let μ := quarticArchHaarMeasure K
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (G : Set (QuarticArchGroup K)), NullMeasurableSet G μ →
      (∀ g ∈ G, ∃ ρ, 0 ≤ ρ ∧ 5*ρ ≤ quarticLatticeSaving K ∧ quarticArchGrowth g B Z ρ) →
      (∫⁻ g in G, ENNReal.ofReal |quarticBodySigned hC X a Z (zero_lt_one.trans_le hZ) (fun _ => 1) q g -
        quarticBodyCylinderMain a S c quarticConductorCutGraph (fun _ => 1)
          (quarticConductorParameter a hC c X) (Z^δ) Z (zero_lt_one.trans_le hZ) q g| ∂μ) ≤
          (∫⁻ g in G, ENNReal.ofReal (quarticBodyExceptionMass a Z (zero_lt_one.trans_le hZ) q g) ∂μ) +
            (∫⁻ g in G, ∑ x ∈ quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g,
              quarticBodyPointError a c quarticConductorCutGraph (fun _ => 1)
                (quarticConductorParameter a hC c X) (Z^δ) q x ∂μ) +
            ENNReal.ofReal (C*Z^(5/6-quarticLatticeSaving K/2))*μ G := by
  intro S μ
  obtain ⟨C,hC',h⟩ := quarticConductor_comparison a hC hS hP c hc hBW B δ hd hsmall
  refine ⟨C,hC',?_⟩
  intro X q Z hZ G hG hg
  rw [←lintegral_add_left (quarticBodyExceptionMass_measurable a Z (zero_lt_one.trans_le hZ) q),
    ←setLIntegral_const,←lintegral_add_right _ measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ hG] with g hmem
  obtain ⟨ρ,hρ,hs,hb⟩ := hg g hmem
  exact h X q Z hZ g ρ hρ hs hb

end SelmerRank.QuarticPoint
