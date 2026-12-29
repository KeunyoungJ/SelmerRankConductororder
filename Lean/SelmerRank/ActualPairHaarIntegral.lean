import SelmerRank.RawPairHaarIntegral

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def localQuotientVector (hC : LocalConductorInput K) (x : FiniteLocalSpace K) : FinitePrime K → ℕ :=
  fun v => localQuotientOrder hC v (x v)

theorem quotientIndexEvent_iff (hC : LocalConductorInput K) (a : PositiveSieveIndex K)
    (x : FiniteLocalSpace K) :
    x ∈ quotientIndexEvent hC a ↔ (∀ v, x v ∈ localGoodPair v) ∧
      localQuotientVector hC x = signedPositiveOrder a.val := by
  constructor
  · intro h
    refine ⟨fun v => ⟨(h v (mem_univ _)).1,(h v (mem_univ _)).2.1⟩,?_⟩
    funext v
    exact (h v (mem_univ _)).2.2
  · rintro ⟨hg,he⟩ v _
    exact ⟨(hg v).1,(hg v).2,congrFun he v⟩

theorem positiveIndex_finite_support (a : PositiveSieveIndex K) :
    {v | signedPositiveOrder a.val v ≠ 0}.Finite := by
  apply a.val.1.finite_toSet.subset
  intro v hv
  by_contra hn
  exact hv (by simp [signedPositiveOrder,show v ∉ a.val.1 from hn])

theorem quotientVector_hasIndex (hC : LocalConductorInput K) (x : FiniteLocalSpace K)
    (hf : {v | localQuotientVector hC x v ≠ 0}.Finite) :
    ∃ a : PositiveSieveIndex K, localQuotientVector hC x = signedPositiveOrder a.val := by
  let S := hf.toFinset
  let a : PositiveSieveIndex K := ⟨⟨S,fun v => localQuotientVector hC x v.val⟩,
    fun v => Nat.pos_of_ne_zero (hf.mem_toFinset.mp v.property)⟩
  refine ⟨a,?_⟩
  funext v
  change _ = if hv : v ∈ S then localQuotientVector hC x v else 0
  by_cases hv : v ∈ S
  · rw [dite_eq_left hv]
  · rw [dite_eq_right hv]
    by_contra hn
    exact hv (hf.mem_toFinset.mpr hn)

theorem positiveQuotientNorm_orderProduct (a : PositiveSieveIndex K) :
    positiveQuotientNorm a = orderProduct (fun v => (signedPositiveOrder a.val v:ℤ)) := by
  unfold positiveQuotientNorm signedPositiveIdeal excessNorm integralIdealOfOrders
  rw [idealOfOrders_norm _ (signedOrders_cofinite a.val).1]

def actualPairVolumeIntegrand (hC : LocalConductorInput K) (X Z : ℝ) (x : FiniteLocalSpace K) : ℝ≥0∞ :=
  if (∀ v, x v ∈ localGoodPair v) ∧ {v | localQuotientVector hC x v ≠ 0}.Finite then
    volume (archConductorCut (K:=K) Z (X*orderProduct (fun v => (localQuotientVector hC x v:ℤ))))
  else 0

theorem rawPairVolumeIntegrand_eq (hC : LocalConductorInput K) (X Z : ℝ) (x : FiniteLocalSpace K) :
    rawPairVolumeIntegrand hC X Z x = actualPairVolumeIntegrand hC X Z x := by
  unfold rawPairVolumeIntegrand actualPairVolumeIntegrand
  by_cases h : (∀ v, x v ∈ localGoodPair v) ∧ {v | localQuotientVector hC x v ≠ 0}.Finite
  · obtain ⟨a,ha⟩ := quotientVector_hasIndex hC x h.2
    have hx := (quotientIndexEvent_iff hC a x).mpr ⟨h.1,ha⟩
    rw [ite_eq_left h,tsum_eq_single a,indicator_of_mem hx,positiveQuotientNorm_orderProduct,ha]
    intro b hb
    exact indicator_of_notMem (fun hh => hb (quotientIndexEvent_unique hC hh hx)) _
  · rw [ite_eq_right h]
    rw [← show (∑' _ : PositiveSieveIndex K, (0:ℝ≥0∞)) = 0 by simp]
    apply tsum_congr
    intro a
    apply indicator_of_notMem
    intro ha
    obtain ⟨hg,he⟩ := (quotientIndexEvent_iff hC a x).mp ha
    apply h
    exact ⟨hg,he.symm ▸ positiveIndex_finite_support a⟩

theorem actualPairVolumeIntegrand_measurable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (X Z : ℝ) : Measurable (actualPairVolumeIntegrand hC X Z) := by
  let := positiveSieveIndex_countable (K:=K)
  rw [← funext (rawPairVolumeIntegrand_eq hC X Z)]
  apply Measurable.tsum
  intro a
  exact measurable_const.indicator (quotientIndexEvent_measurable hC hS a)

theorem rawPairVolume_actual_integral (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (X Z : ℝ) (hZ : 0 < Z) :
    rawPairVolume hC X Z =
      (∫⁻ x, actualPairVolumeIntegrand hC X Z x ∂rawPairHaarLaw K).toReal/baseCovolume K := by
  rw [rawPairVolume_integral hC hS X Z hZ,funext (rawPairVolumeIntegrand_eq hC X Z)]

theorem rawPairHaarLaw_ae_finite_bad (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    ∀ᵐ x ∂rawPairHaarLaw K, {v : FinitePrime K | x v ∉ localQuotientStratum hC v 0}.Finite := by
  let := finitePrime_countable (K:=K)
  let A := fun v : FinitePrime K => {x : FiniteLocalSpace K | x v ∉ localQuotientStratum hC v 0}
  apply ae_finite_setOfPred_mem (s:=A)
  have he (v : FinitePrime K) : rawPairHaarLaw K (A v) =
      localPairHaar v (localQuotientStratum hC v 0)ᶜ :=
    (measurePreserving_eval_infinitePi (localPairHaar (K:=K)) v).measure_preimage
      (localQuotientStratum_measurable hC hS v 0).compl.nullMeasurableSet
  simp_rw [he]
  have hf := weighted_negative_summable hC hS (by norm_num : (0:ℝ)≤0) (by norm_num)
  simp only [Real.rpow_zero,one_mul] at hf
  have hmass (v : FinitePrime K) : (localPairHaar v).real (localQuotientStratum hC v 0)ᶜ =
      sieveNegativeMass hC v := by
    rw [measureReal_compl (localQuotientStratum_measurable hC hS v 0),probReal_univ,sieveNegativeMass,localDensity]
  have hsum : Summable (fun v : FinitePrime K => (localPairHaar v).real (localQuotientStratum hC v 0)ᶜ) := by
    simpa only [hmass] using hf
  have hh := ENNReal.ofReal_tsum_of_nonneg
    (fun v => measureReal_nonneg (μ:=localPairHaar v) (s:=(localQuotientStratum hC v 0)ᶜ)) hsum
  simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  rw [← hh]
  exact ENNReal.ofReal_ne_top

theorem rawPairVolume_integral_good (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (X Z : ℝ) (hZ : 0 < Z) :
    rawPairVolume hC X Z =
      (∫⁻ x, (if ∀ v, x v ∈ localGoodPair v then
        volume (archConductorCut (K:=K) Z (X*orderProduct (fun v => (localQuotientVector hC x v:ℤ))))
        else 0) ∂rawPairHaarLaw K).toReal/baseCovolume K := by
  rw [rawPairVolume_actual_integral hC hS X Z hZ]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [rawPairHaarLaw_ae_finite_bad hC hS] with x hx
  by_cases hg : ∀ v, x v ∈ localGoodPair v
  · have hf : {v | localQuotientVector hC x v ≠ 0}.Finite := by
      apply hx.subset
      intro v hv hh
      exact hv hh.2.2
    rw [actualPairVolumeIntegrand,ite_eq_left ⟨hg,hf⟩,ite_eq_left hg]
  · simp [actualPairVolumeIntegrand,hg]

end SelmerRank
