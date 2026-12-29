import SelmerRank.QuarticCellTest
import SelmerRank.QuarticCellArchVolume
import SelmerRank.QuarticCellFiniteMass
import SelmerRank.QuarticBodyRawPairMain

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticArchChart
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (a : IntegralContent K) (c n : ℕ)
    (hc : ∀ v : FinitePrime K,
      n + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728 ≤ c)
    (hcong : ∀ (v : FinitePrime K) (p q : LocalIntegers v × LocalIntegers v),
      localPairCongruent v n p q →
        (p ∈ cellLocalEvent R H Γ i.1 i.2.1 v ↔ q ∈ cellLocalEvent R H Γ i.1 i.2.1 v))
    (hi : twistSpecialPrimes H Γ ⊆ i.1.1)

def quarticRawCellMain (X Z : ℝ) : ℝ :=
  quarticBodyPairScale K * (cellPairVolume R H Γ i X (2*Z) - cellPairVolume R H Γ i X Z)

include hR hc hcong hi in
theorem quarticCellBodyMain_eq (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z) :
    bodyHaarMain a c (quarticCellCutGraph H Γ i) (quarticCellWeight R H Γ i a c)
      (fun _ => quarticCellParameter H Γ i a X) Z (quarticCellPrimeSet H Γ i a) =
        quarticRawCellMain R H Γ i X Z := by
  let F := quarticNormalizeFinitePair a ∘ quarticFinitePairMap
  let T := F ⁻¹' quarticCompletedCellEvent R H Γ i
  let W (y : AdelicVectors K 5) := ENNReal.ofReal (quarticFullVectorWeight a y)
  let V := volume.real (shellBase (quarticCellCutGraph H Γ i) a Z (quarticCellParameter H Γ i a X))
  have hT : MeasurableSet T := (quarticCompletedCellEvent_measurable R H Γ i hR).preimage
    ((quarticNormalizeFinitePair_measurable a).comp quarticFinitePairMap_measurable)
  have hw : AEMeasurable W (vectorLaw K 5) := (quarticFullVectorWeight_aemeasurable a).ennreal_ofReal
  have hfin : ∀ᵐ y ∂vectorLaw K 5, T.indicator W y < ⊤ := by
    filter_upwards with y
    by_cases hy : y ∈ T <;> simp [hy,W]
  have hmass : (∫ y, (T.indicator W y).toReal ∂vectorLaw K 5) =
      ((vectorLaw K 5).withDensity W).real T := by
    rw [integral_toReal (hw.indicator hT) hfin,lintegral_indicator hT,
      Measure.real_def,withDensity_apply W hT]
  have hr : bodyHaarMain a c (quarticCellCutGraph H Γ i) (quarticCellWeight R H Γ i a c)
      (fun _ => quarticCellParameter H Γ i a X) Z (quarticCellPrimeSet H Γ i a) =
        bodyArchScale K * (V * (∫ y, (T.indicator W y).toReal ∂vectorLaw K 5)) := by
    unfold bodyHaarMain
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [quarticDeltaStarData.record_ae (K := K) (by decide) (by decide)] with y hy
    by_cases hzero : quarticFullVectorWeight a y = 0
    · simp [hzero, W, Set.indicator_apply]
    obtain ⟨p,hp,he⟩ := quarticConductorPair_good a y hy hzero
    have hE : y ∈ T ↔ p ∈ cellFiniteEvent R H Γ i := by
      change F y ∈ quarticCompletedCellEvent R H Γ i ↔ _
      rw [show F y = quarticFinitePairCast p from he,
        ← quarticCompletedCellEvent_preimage R H Γ i]
      rfl
    have hn : 0 ≤ quarticFullVectorWeight a y := by
      rw [quarticFullVectorWeight_eq_active a y hy.1 hy.2]
      exact Finset.prod_nonneg fun v _ => (quarticPlaceWeight_mem_Icc v _ _).1
    rw [quarticCellWeight_normalized R H Γ i a c n hc hcong hi y hy p hp he]
    by_cases hyT : y ∈ T
    · simp [ind,hyT,hE.mp hyT,hn,W,V,mul_comm]
    · have hp' : p ∉ cellFiniteEvent R H Γ i := fun h => hyT (hE.mpr h)
      simp [ind,hyT,hp']
  rw [hr,hmass,Measure.real_def,quarticCompletedCellEvent_mass R H Γ i hR a hI hM,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal quarticLocalPushforwardFactor_product.2.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((excessNorm a)^10)⁻¹),
    ← Measure.real_def, cellFiniteEvent_mass R H hR Γ i]
  change bodyArchScale K * (V * _) = _
  rw [show V = (excessNorm a)^10 *
      (volume.real (cellArchEvent H Γ i X (2*Z)) - volume.real (cellArchEvent H Γ i X Z)) from
      quarticCellArchShell_volume H Γ i a X Z hX hZ,
    quarticRawCellMain,quarticBodyPairScale,
    cellPairVolume_product_measure R H hR Γ i X (2*Z) hX (by positivity),
    cellPairVolume_product_measure R H hR Γ i X Z hX hZ]
  simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [← Measure.real_def (μ := rawPairHaarLaw K), cellFiniteEvent_mass R H hR Γ i]
  have hn : excessNorm a ≠ 0 := (zero_lt_one.trans_le (excessNorm_one_le a)).ne'
  field_simp [baseCovolume_pos.ne', hn]

include hR hc hcong hi in
theorem quarticCellCylinder_raw (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (hc₀ : quarticBodyPrecision a ≤ c) (X Z δ : ℝ) (hX : 0 < X) (hZ : 0 < Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    |quarticBodyCylinderMain a (quarticCellPrimeSet H Γ i a).val c (quarticCellCutGraph H Γ i)
      (quarticCellWeight R H Γ i a c) (fun _ => quarticCellParameter H Γ i a X) (Z^δ) Z hZ q g -
      quarticRawCellMain R H Γ i X Z| ≤
      (bodyArchScale K * bodyShellBound a 1 * bodyRecordPenalty a 1 (quarticCellPrimeSet H Γ i a)) *
        Z^(5/6-δ/24:ℝ) := by
  rw [← quarticCellBodyMain_eq R H Γ i hR a c n hc hcong hi hI hM X Z hX hZ,
    ← bodyHaarError_power a Z δ hZ (quarticCellPrimeSet H Γ i a)]
  exact quarticBodyCylinderMain_haar_tail a c (quarticCellCutGraph H Γ i)
    (quarticCellWeight R H Γ i a c) (fun _ => quarticCellParameter H Γ i a X) hc₀
    (quarticCellCutGraph_definable H Γ i) (quarticCellWeight_abs R H Γ i a c)
    _ _ (Real.rpow_pos_of_pos hZ _) hZ q g (quarticCellPrimeSet H Γ i a)

end SelmerRank.QuarticPoint
