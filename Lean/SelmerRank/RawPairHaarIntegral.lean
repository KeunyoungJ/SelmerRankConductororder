import SelmerRank.PositivePairVolume

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawPairHaarLaw (K : Type) [Field K] [NumberField K] : Measure (FiniteLocalSpace K) :=
  Measure.infinitePi (localPairHaar (K:=K))

instance rawPairHaarLaw_probability : IsProbabilityMeasure (rawPairHaarLaw K) := by
  unfold rawPairHaarLaw
  infer_instance

theorem positiveSieveIndex_countable : Countable (PositiveSieveIndex K) := by
  let := finitePrime_countable (K:=K)
  infer_instance

def quotientIndexEvent (hC : LocalConductorInput K) (a : PositiveSieveIndex K) :
    Set (FiniteLocalSpace K) :=
  Set.univ.pi (fun v => localQuotientStratum hC v (signedPositiveOrder a.val v))

theorem quotientIndexEvent_measurable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (a : PositiveSieveIndex K) : MeasurableSet (quotientIndexEvent hC a) := by
  let := finitePrime_countable (K:=K)
  exact MeasurableSet.pi countable_univ (fun v _ => localQuotientStratum_measurable hC hS v _)

theorem positiveIndexMass_measure (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (a : PositiveSieveIndex K) :
    (rawPairHaarLaw K).real (quotientIndexEvent hC a) = positiveIndexMass hC a := by
  let := finitePrime_countable (K:=K)
  let S := a.val.1
  let f : FinitePrime K → ℝ≥0∞ := fun v => localPairHaar v (localQuotientStratum hC v (signedPositiveOrder a.val v))
  let g : FinitePrime K → ℝ≥0∞ := fun v => if v ∈ S then f v else 1
  let h : FinitePrime K → ℝ≥0∞ := fun v => if v ∈ S then 1 else f v
  have hf : ∀ v, f v ≤ 1 := fun _ => MeasureTheory.prob_le_one
  have hg : ∀ v, g v ≤ 1 := by intro v; by_cases hv : v ∈ S <;> simp [g,hv,hf]
  have hh : ∀ v, h v ≤ 1 := by intro v; by_cases hv : v ∈ S <;> simp [h,hv,hf]
  have hprod := (probabilityProduct_hasProd_real g hg).mul (probabilityProduct_hasProd_real h hh)
  have he : (fun v => (g v).toReal*(h v).toReal) = fun v => (f v).toReal := by
    funext v
    by_cases hv : v ∈ S <;> simp [g,h,hv]
  rw [he] at hprod
  have hg' : (∏' v,g v).toReal = positiveHaarCoeff hC a := by
    have hgprod : HasProd (fun v => (g v).toReal) (∏ v ∈ S, (f v).toReal) := by
      have hp := hasProd_prod_of_ne_finset_one (L:=SummationFilter.unconditional _) (s:=S) (f:=fun v => (g v).toReal)
        (by intro v hv; simp [g,hv])
      convert hp using 1
      apply Finset.prod_congr rfl
      intro v hv
      simp [g,hv]
    rw [(probabilityProduct_hasProd_real g hg).unique hgprod]
    unfold positiveHaarCoeff
    rw [← Finset.prod_attach S (fun v => (f v).toReal)]
    apply Finset.prod_congr rfl
    intro v _
    simp [f,localDensity,Measure.real_def,signedPositiveOrder,v.property,S]
  have hh' : (∏' v,h v).toReal = ∏' v : FinitePrime K, (if v ∈ S then 1 else localDensity hC v 0) := by
    rw [← (probabilityProduct_hasProd_real h hh).tprod_eq]
    apply tprod_congr
    intro v
    by_cases hv : v ∈ S
    · simp [h,hv]
    · simp [h,hv,f,localDensity,Measure.real_def,signedPositiveOrder,S] at *
  rw [Measure.real_def,rawPairHaarLaw,quotientIndexEvent,
    Measure.infinitePi_pi_univ _ (fun v => localQuotientStratum_measurable hC hS v _)]
  change (∏' v,f v).toReal = _
  rw [(probabilityProduct_hasProd_real f hf).unique hprod,hg',hh',positiveIndexMass]

theorem PositiveSieveIndex.order_injective :
    Function.Injective (fun a : PositiveSieveIndex K => signedPositiveOrder a.val) := by
  intro a b he
  change signedPositiveOrder a.val = signedPositiveOrder b.val at he
  apply Subtype.ext
  have hmem (c : PositiveSieveIndex K) (v : FinitePrime K) : v ∈ c.val.1 ↔ 0 < signedPositiveOrder c.val v := by
    by_cases hv : v ∈ c.val.1
    · simp [signedPositiveOrder,hv,c.property ⟨v,hv⟩]
    · simp [signedPositiveOrder,hv]
  apply sieveIndex_ext
  · ext v
    rw [hmem a,hmem b,he]
  · intro v w hv
    calc
      a.val.2 v = signedPositiveOrder a.val v.val := by simp [signedPositiveOrder,v.property]
      _ = signedPositiveOrder b.val w.val := by rw [he,hv]
      _ = b.val.2 w := by simp [signedPositiveOrder,w.property]

theorem quotientIndexEvent_unique (hC : LocalConductorInput K) {a b : PositiveSieveIndex K} {x : FiniteLocalSpace K}
    (ha : x ∈ quotientIndexEvent hC a) (hb : x ∈ quotientIndexEvent hC b) : a = b := by
  apply PositiveSieveIndex.order_injective
  funext v
  have ha' := ha v (mem_univ _)
  have hb' := hb v (mem_univ _)
  exact ha'.2.2.symm.trans hb'.2.2

def rawPairVolumeIntegrand (hC : LocalConductorInput K) (X Z : ℝ) (x : FiniteLocalSpace K) : ℝ≥0∞ :=
  ∑' a : PositiveSieveIndex K, (quotientIndexEvent hC a).indicator
    (fun _ => volume (archConductorCut (K:=K) Z (X*positiveQuotientNorm a))) x

theorem rawPairVolume_integral (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (X Z : ℝ) (hZ : 0 < Z) :
    rawPairVolume hC X Z =
      (∫⁻ x, rawPairVolumeIntegrand hC X Z x ∂rawPairHaarLaw K).toReal/baseCovolume K := by
  let := positiveSieveIndex_countable (K:=K)
  let : IsProbabilityMeasure (rawPairHaarLaw K) := by unfold rawPairHaarLaw; infer_instance
  rw [rawPairVolume_positive_series hC hS X Z hZ]
  unfold rawPairVolumeIntegrand
  rw [lintegral_tsum]
  · congr 1
    have hterm (a : PositiveSieveIndex K) :
        (∫⁻ x, (quotientIndexEvent hC a).indicator
          (fun _ => volume (archConductorCut (K:=K) Z (X*positiveQuotientNorm a))) x ∂rawPairHaarLaw K) =
        volume (archConductorCut (K:=K) Z (X*positiveQuotientNorm a)) * rawPairHaarLaw K (quotientIndexEvent hC a) := by
      rw [lintegral_indicator (quotientIndexEvent_measurable hC hS a),lintegral_const,
        Measure.restrict_apply MeasurableSet.univ,univ_inter]
    simp_rw [hterm]
    rw [ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (archConductorCut_finite _ _ hZ).ne (measure_ne_top _ _))]
    apply tsum_congr
    intro a
    rw [ENNReal.toReal_mul]
    change positiveIndexMass hC a * volume.real (archConductorCut Z (X*positiveQuotientNorm a)) =
      volume.real (archConductorCut Z (X*positiveQuotientNorm a))* (rawPairHaarLaw K).real (quotientIndexEvent hC a)
    rw [positiveIndexMass_measure hC hS,mul_comm]
  · intro a
    exact (measurable_const.indicator (quotientIndexEvent_measurable hC hS a)).aemeasurable

end SelmerRank
