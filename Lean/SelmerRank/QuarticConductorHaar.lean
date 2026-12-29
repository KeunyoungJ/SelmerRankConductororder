import SelmerRank.QuarticConductorTest
import SelmerRank.QuarticCompletedPairVolume
import SelmerRank.QuarticArchShellVolume

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

open QuarticArchChart

variable (a : IntegralContent K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (c : ℕ) (hc : quarticConductorPrecision a hC hS hP ≤ c) (X Z : ℝ)

def quarticConductorShell (y : AdelicVectors K 5) : Set (ArchPair K) :=
  let S := quarticWeightExceptionalPlaces a
  let A := quarticDeltaStarData.activePrimes S y
  shellBase quarticConductorCutGraph a Z (quarticConductorParameter a hC c X
    (quarticBodyLabels c y (S ∪ A)))

theorem quarticConductorShell_iff (y : AdelicVectors K 5) (p : ArchPair K) :
    p ∈ quarticConductorShell a hC c X Z y ↔
      quarticShellSlice a Z p ∧ quarticConductorFull a hC c X p y = 1 := by
  simp [quarticConductorShell,shellBase,quarticConductorFull,quarticBodyFullAux,
    quarticDefaultRecordPrimeSet,quarticBodyAux,quarticConductorCutGraph]

theorem quarticConductorShell_add (hZ : 0 < Z) (W : ℝ) :
    volume (shellBase quarticConductorCutGraph a Z W) +
      volume (archConductorCut (K:=K) ((excessNorm a)^12*Z) W) =
      volume (archConductorCut (K:=K) ((excessNorm a)^12*(2*Z)) W) := by
  let L := archConductorCut (K:=K) ((excessNorm a)^12*Z) W
  let U := archConductorCut (K:=K) ((excessNorm a)^12*(2*Z)) W
  let T := shellBase quarticConductorCutGraph a Z W
  have hd : Disjoint T L := Set.disjoint_left.mpr fun _ hp hl => (not_lt.mpr hp.1.2.1) hl.2.1
  have h : T ∪ L = U := by
    ext p
    constructor
    · rintro (⟨⟨hp,_,hu⟩,_,hw⟩|⟨hp,hl,hw⟩)
      · exact ⟨hp,hu,hw⟩
      · exact ⟨hp,hl.trans (mul_lt_mul_of_pos_left (by linarith)
          (pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _)),hw⟩
    · rintro ⟨hp,hu,hw⟩
      rcases lt_or_ge (archPairHeight p) ((excessNorm a)^12*Z) with hl|hl
      · exact .inr ⟨hp,hl,hw⟩
      · exact .inl ⟨⟨hp,hl,hu⟩,0,hw⟩
  rw [←measure_union hd (archConductorCut_measurable _ _),h]

theorem quarticCompletedPairVolumeIntegrand_index (r : FiniteLocalSpace K)
    (i : PositiveSieveIndex K) (hi : r ∈ quotientIndexEvent hC i) :
    quarticCompletedPairVolumeIntegrand hC a X Z (quarticFinitePairCast r) =
      volume (archConductorCut (K:=K) ((excessNorm a)^12*Z)
        ((excessNorm a)^12*(X*positiveQuotientNorm i))) := by
  have he (j : PositiveSieveIndex K) :
      quarticFinitePairCast r ∈ quarticCompletedIndexEvent hC j ↔ r ∈ quotientIndexEvent hC j :=
    Set.ext_iff.mp (quarticFinitePairCast_preimage_index hC j) r
  rw [quarticCompletedPairVolumeIntegrand,tsum_eq_single i,indicator_of_mem ((he i).mpr hi)]
  intro j hj
  exact indicator_of_notMem (fun hh => hj (quotientIndexEvent_unique hC ((he j).mp hh) hi)) _

include hc

theorem quarticConductorShell_volume (hZ : 0 < Z) (y : AdelicVectors K 5)
    (hy : quarticRecordGood y) (hw : quarticFullVectorWeight a y ≠ 0) :
    let z := quarticNormalizeFinitePair a (quarticFinitePairMap y)
    volume (quarticConductorShell a hC c X Z y) + quarticCompletedPairVolumeIntegrand hC a X Z z =
      quarticCompletedPairVolumeIntegrand hC a X (2*Z) z := by
  obtain ⟨r,i,he,hi⟩ := quarticConductorPair_index a hC y hy hw
  have ht := quarticConductorParameter_index a hC hS hP c hc X y hy r i he hi
  dsimp only [quarticConductorShell] at ht ⊢
  rw [he,ht,quarticCompletedPairVolumeIntegrand_index a hC X Z r i hi,
    quarticCompletedPairVolumeIntegrand_index a hC X (2*Z) r i hi,
    quarticConductorShell_add a Z hZ]

/-- Exact finite-place Haar integral of the full recorded conductor shell.
The lower endpoint contributes to the shell. The identity uses addition so
that no subtraction of infinite terms is involved. -/
theorem quarticConductorShell_finiteLaw (hZ : 0 < Z)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    let k := ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v)
    (∫⁻ y, ENNReal.ofReal (quarticFullVectorWeight a y) *
        volume (quarticConductorShell a hC c X Z y) ∂vectorLaw K 5) +
      k * (∫⁻ p, rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K) =
      k * (∫⁻ p, rawPairVolumeIntegrand hC X (2*Z) p ∂rawPairHaarLaw K) := by
  dsimp only
  let F := quarticNormalizeFinitePair a ∘ quarticFinitePairMap
  let G (T : ℝ) := quarticCompletedPairVolumeIntegrand hC a X T ∘ F
  let w (y : AdelicVectors K 5) := ENNReal.ofReal (quarticFullVectorWeight a y)
  have hm (T : ℝ) : AEMeasurable (G T) (vectorLaw K 5) :=
    ((quarticCompletedPairVolumeIntegrand_measurable hC hS a X T).comp
      ((quarticNormalizeFinitePair_measurable a).comp quarticFinitePairMap_measurable)).aemeasurable
  have hw : AEMeasurable w (vectorLaw K 5) := (quarticFullVectorWeight_aemeasurable a).ennreal_ofReal
  rw [←quarticCompletedPairVolume_finiteLaw hC hS a hI hM X Z,
    ←quarticCompletedPairVolume_finiteLaw hC hS a hI hM X (2*Z)]
  change _ + (∫⁻ y, G Z y ∂(vectorLaw K 5).withDensity w) =
    (∫⁻ y, G (2*Z) y ∂(vectorLaw K 5).withDensity w)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw (hm Z),
    lintegral_withDensity_eq_lintegral_mul₀ hw (hm (2*Z)),
    ←lintegral_add_right' _ (hw.mul (hm Z))]
  apply lintegral_congr_ae
  filter_upwards [quarticDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
  change w y * _ + w y * G Z y = w y * G (2*Z) y
  rw [←mul_add]
  by_cases hz : quarticFullVectorWeight a y = 0
  · simp [w,hz]
  exact congrArg (w y * ·) (quarticConductorShell_volume a hC hS hP c hc X Z hZ y hy hz)

end SelmerRank.QuarticPoint
