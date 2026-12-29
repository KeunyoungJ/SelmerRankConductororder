import SelmerRank.QuarticFinitePairNormalization
import SelmerRank.ActualPairHaarIntegral

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField Set MeasureTheory SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticIntegralPairCast_measurableEmbedding (v : FinitePrime K) :
    MeasurableEmbedding (quarticIntegralPairCast v) := by
  let O := LocalIntegers v
  let E := LocalField v
  have hO' : Topology.IsClosedEmbedding (Subtype.val : O→E) :=
    (localRing_isCompact v).isClosed.isClosedEmbedding_subtypeVal
  have hO : MeasurableEmbedding (Subtype.val : O→E) := hO'.measurableEmbedding
  let e := (Homeomorph.finTwoArrow (X:=E)).symm
  exact e.measurableEmbedding.comp (hO.prodMap hO)

def quarticCompletedIndexEvent (hC : LocalConductorInput K) (i : PositiveSieveIndex K) :
    Set (QuarticFinitePairSpace K) :=
  Set.univ.pi (fun v=>quarticIntegralPairCast v '' localQuotientStratum hC v (signedPositiveOrder i.val v))

theorem quarticCompletedIndexEvent_measurable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (i : PositiveSieveIndex K) : MeasurableSet (quarticCompletedIndexEvent hC i) := by
  let := finitePrime_countable (K:=K)
  exact MeasurableSet.univ_pi (fun v=>(quarticIntegralPairCast_measurableEmbedding v).measurableSet_image.mpr
    (localQuotientStratum_measurable hC hS v _))

theorem quarticFinitePairCast_preimage_index (hC : LocalConductorInput K) (i : PositiveSieveIndex K) :
    quarticFinitePairCast ⁻¹' quarticCompletedIndexEvent hC i=quotientIndexEvent hC i := by
  ext x
  simp only [Set.mem_preimage,quarticCompletedIndexEvent,quotientIndexEvent,Set.mem_univ_pi,quarticFinitePairCast]
  constructor
  · intro h v
    obtain ⟨y,hy,he⟩ := h v
    exact (quarticIntegralPairCast_measurableEmbedding v).injective he ▸ hy
  · exact fun h v=>⟨x v,h v,rfl⟩

def quarticCompletedPairVolumeIntegrand (hC : LocalConductorInput K)
    (a : IntegralContent K) (X Z : ℝ) (x : QuarticFinitePairSpace K) : ℝ≥0∞ :=
  ∑' i : PositiveSieveIndex K, (quarticCompletedIndexEvent hC i).indicator
    (fun _=>volume (archConductorCut (K:=K) ((excessNorm a)^12*Z)
      ((excessNorm a)^12*(X*positiveQuotientNorm i)))) x

theorem quarticCompletedPairVolumeIntegrand_measurable (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (a : IntegralContent K) (X Z : ℝ) :
    Measurable (quarticCompletedPairVolumeIntegrand hC a X Z) := by
  let := positiveSieveIndex_countable (K:=K)
  apply Measurable.tsum
  intro i
  exact measurable_const.indicator (quarticCompletedIndexEvent_measurable hC hS i)

theorem quarticCompletedPairVolumeIntegrand_cast (hC : LocalConductorInput K)
    (a : IntegralContent K) (X Z : ℝ) (x : FiniteLocalSpace K) :
    quarticCompletedPairVolumeIntegrand hC a X Z (quarticFinitePairCast x)=
      ENNReal.ofReal ((excessNorm a)^10) * rawPairVolumeIntegrand hC X Z x := by
  have hn : 0<excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  have h (i : PositiveSieveIndex K) :
      volume (archConductorCut (K:=K) ((excessNorm a)^12*Z)
        ((excessNorm a)^12*(X*positiveQuotientNorm i)))=
      ENNReal.ofReal ((excessNorm a)^10) * volume (archConductorCut (K:=K) Z (X*positiveQuotientNorm i)) := by
    rw [archConductorCut_scale Z _ _ (pow_pos hn 12),←Real.rpow_natCast_mul hn.le]
    norm_num [Real.rpow_ofNat]
  unfold quarticCompletedPairVolumeIntegrand rawPairVolumeIntegrand
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  have he : quarticFinitePairCast x∈quarticCompletedIndexEvent hC i ↔ x∈quotientIndexEvent hC i :=
    Set.ext_iff.mp (quarticFinitePairCast_preimage_index hC i) x
  by_cases hx : x∈quotientIndexEvent hC i <;> simp [hx,he,h i]

theorem rawPairVolumeIntegrand_restrict_good (hC : LocalConductorInput K) (X Z : ℝ) :
    (Set.univ.pi (fun v=>localGoodPair v)).indicator (rawPairVolumeIntegrand hC X Z) =
      rawPairVolumeIntegrand hC X Z := by
  funext x
  by_cases h : x∈Set.univ.pi (fun v=>localGoodPair v)
  · exact Set.indicator_of_mem h _
  rw [Set.indicator_of_notMem h,rawPairVolumeIntegrand]
  have he (i : PositiveSieveIndex K) : x∉quotientIndexEvent hC i :=
    fun hi=>h (fun v _=>⟨(hi v (mem_univ v)).1,(hi v (mem_univ v)).2.1⟩)
  simp [he]

theorem quarticCompletedPairVolume_finiteLaw (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (a : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) (X Z : ℝ) :
    (∫⁻ x, quarticCompletedPairVolumeIntegrand hC a X Z
      (quarticNormalizeFinitePair a (quarticFinitePairMap x)) ∂
        (vectorLaw K 5).withDensity (fun x=>ENNReal.ofReal (quarticFullVectorWeight a x))) =
      ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) *
        ∫⁻ p, rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K := by
  let η := quarticCompletedPairVolumeIntegrand hC a X Z
  have hη : Measurable η := quarticCompletedPairVolumeIntegrand_measurable hC hS a X Z
  let F := quarticNormalizeFinitePair a ∘ quarticFinitePairMap
  have hF : Measurable F := (quarticNormalizeFinitePair_measurable a).comp quarticFinitePairMap_measurable
  let := finitePrime_countable (K:=K)
  have hG : MeasurableSet (Set.univ.pi (fun v : FinitePrime K=>localGoodPair v)) :=
    MeasurableSet.univ_pi localGoodPair_measurable
  change (∫⁻ x,η (F x) ∂_)=_
  rw [←lintegral_map hη hF,show F=quarticNormalizeFinitePair a ∘ quarticFinitePairMap from rfl,
    quarticFiniteHaar_normalized_pushforward a hI hM,lintegral_smul_measure,
    lintegral_map hη quarticFinitePairCast_measurable]
  dsimp only [η]
  simp_rw [quarticCompletedPairVolumeIntegrand_cast]
  rw [lintegral_const_mul'' _ (actualPairVolumeIntegrand_measurable hC hS X Z |>.aemeasurable.congr
    (Filter.Eventually.of_forall fun x=>(rawPairVolumeIntegrand_eq hC X Z x).symm)),
    ←lintegral_indicator hG,rawPairVolumeIntegrand_restrict_good]
  have hp : 0<(excessNorm a)^10 := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _
  let k := ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v)
  change (k*ENNReal.ofReal (((excessNorm a)^10)⁻¹))*(ENNReal.ofReal ((excessNorm a)^10)*
    (∫⁻ p,rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K))=_
  rw [mul_assoc k,←mul_assoc (ENNReal.ofReal (((excessNorm a)^10)⁻¹)),
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one,one_mul]

end SelmerRank
