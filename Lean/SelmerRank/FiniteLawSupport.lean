import SelmerRank.LocalWeightedLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem weightedLocalFactor_half_le (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (v : FinitePrime K) :
    1/2 ≤ weightedLocalFactor hC s v := by
  have h := (localDensity_hasSum hC hS v).summable.tsum_le_tsum (localDensity_le_weighted hC hs v)
    (weightedLocalDensity_summable hC hs' v)
  rw [(localDensity_hasSum hC hS v).tsum_eq] at h
  have hq : (2:ℝ) ≤ primeNorm v^10 := (by norm_num : (2:ℝ) ≤ 2^10).trans
    (pow_le_pow_left₀ (by norm_num) (primeNorm_two_le v) _)
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hq
  exact (show 1/2 ≤ 1-1/primeNorm v^10 by linarith).trans h

theorem weightedLocalMeasure_event_le (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : s < 1)
    (v : FinitePrime K) (A : Set (LocalIntegers v × LocalIntegers v)) (hA : MeasurableSet A) :
    (weightedLocalMeasure hC s v).real A ≤ (localPairHaar v).real A + weightedLocalTail hC s v := by
  have h := weightedLocalMeasure_apply hC hS s v A hA
  rw [tsum_eq_zero_add' ENNReal.summable] at h
  simp only [Nat.cast_zero,mul_zero,Real.rpow_zero,ENNReal.ofReal_one,one_mul] at h
  have hb : (∑' j : ℕ, ENNReal.ofReal (primeNorm v^(s*(↑(j+1):ℝ))) *
        localPairHaar v (localQuotientStratum hC v (j+1) ∩ A)) ≤
      ENNReal.ofReal (weightedLocalTail hC s v) := by
    rw [weightedLocalTail,ENNReal.ofReal_tsum_of_nonneg
      (fun j => weightedLocalDensity_nonneg hC s v (j+1))
      ((summable_nat_add_iff 1).mpr (weightedLocalDensity_summable hC hs v))]
    apply ENNReal.tsum_le_tsum
    intro j
    rw [weightedLocalDensity,ENNReal.ofReal_mul (Real.rpow_nonneg (primeNorm_pos v).le _),
      localDensity,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact mul_le_mul_of_nonneg_left (measure_mono (Set.inter_subset_left)) zero_le
  have he : weightedLocalMeasure hC s v A ≤
      ENNReal.ofReal ((localPairHaar v).real A + weightedLocalTail hC s v) := by
    rw [h,ENNReal.ofReal_add measureReal_nonneg (weightedLocalTail_nonneg hC s v),
      Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact add_le_add (measure_mono (Set.inter_subset_right)) hb
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (add_nonneg (show 0 ≤ (localPairHaar v).real A from measureReal_nonneg)
    (weightedLocalTail_nonneg hC s v))] at hh
  exact hh

theorem localWeightedProbability_event_le (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (v : FinitePrime K) (A : Set (LocalIntegers v × LocalIntegers v)) (hA : MeasurableSet A) :
    (localWeightedProbability hC s v).real A ≤
      2*((localPairHaar v).real A + weightedLocalTail hC s v) := by
  have hpos := weightedLocalFactor_pos hC hS hs hs' v
  rw [localWeightedProbability,Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal hpos.le,← Measure.real_def]
  have h := (inv_le_inv₀ hpos (by norm_num : (0:ℝ) < 1/2)).mpr (weightedLocalFactor_half_le hC hS hs hs' v)
  norm_num at h
  exact mul_le_mul h (weightedLocalMeasure_event_le hC hS hs' v A hA) measureReal_nonneg (by norm_num)

def localAdditiveRegion (v : FinitePrime K) : Set (LocalIntegers v × LocalIntegers v) :=
  (localResidueIdeal v 1 : Set (LocalIntegers v)) ×ˢ localResidueIdeal v 1

theorem localAdditiveRegion_measurable (v : FinitePrime K) :
    MeasurableSet (localAdditiveRegion v) :=
  (localResidueIdeal_open v 1).measurableSet.prod (localResidueIdeal_open v 1).measurableSet

theorem localAdditiveProbability_summable (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun v : FinitePrime K => (localWeightedProbability hC s v).real (localAdditiveRegion v)) := by
  have h := primeNorm_series (K := K) (s := 2) (by norm_num)
  have h' := weightedLocalTail_summable hC hs'
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _ ((h.add h').mul_left 2)
  intro v
  have hh := localWeightedProbability_event_le hC hS hs hs' v _ (localAdditiveRegion_measurable v)
  rwa [localAdditiveRegion,localRectangle_mass,show 1+1=2 by decide,← Real.rpow_ofNat] at hh

theorem finitePrime_countable : Countable (FinitePrime K) := by
  have h (n : ℕ) : {v : FinitePrime K | v.asIdeal.absNorm ≤ n}.Finite :=
    (smallPrimes_finite K n).subset fun v hv => Or.inr hv
  apply Set.countable_univ_iff.mp
  have he : (Set.univ : Set (FinitePrime K)) = ⋃ n : ℕ, {v | v.asIdeal.absNorm ≤ n} := by
    ext v
    simp
    exact ⟨v.asIdeal.absNorm,le_rfl⟩
  rw [he]
  exact Set.countable_iUnion (fun n => (h n).countable)

theorem finiteProductLaw_ae_primitive (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ∀ᵐ x ∂finiteProductLaw hC s, ∀ v, localPrimitive v (x v) ∧ localForm v (x v) ≠ 0 := by
  let := finitePrime_countable (K := K)
  let (v : FinitePrime K) := localWeightedProbability_isProbability hC hS hs hs' v
  rw [ae_all_iff]
  intro v
  exact (measurePreserving_eval_infinitePi (localWeightedProbability hC s) v).quasiMeasurePreserving.ae
    (weightedLocalProbability_support hC hS s v)

theorem finiteProductLaw_ae_finite_additive (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ∀ᵐ x ∂finiteProductLaw hC s, {v : FinitePrime K | x v ∈ localAdditiveRegion v}.Finite := by
  let := finitePrime_countable (K := K)
  let (v : FinitePrime K) := localWeightedProbability_isProbability hC hS hs hs' v
  let A := fun v : FinitePrime K => {x : (w : FinitePrime K) → LocalIntegers w × LocalIntegers w | x v ∈ localAdditiveRegion v}
  apply ae_finite_setOfPred_mem (s := A)
  have he (v : FinitePrime K) : finiteProductLaw hC s (A v) =
      localWeightedProbability hC s v (localAdditiveRegion v) :=
    (measurePreserving_eval_infinitePi (localWeightedProbability hC s) v).measure_preimage
      (localAdditiveRegion_measurable v).nullMeasurableSet
  simp_rw [he]
  have hf := ENNReal.ofReal_tsum_of_nonneg
    (fun v => measureReal_nonneg (μ := localWeightedProbability hC s v) (s := localAdditiveRegion v))
    (localAdditiveProbability_summable hC hS hs hs')
  simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hf
  rw [← hf]
  exact ENNReal.ofReal_ne_top

theorem localQuotientTail_measurable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (v : FinitePrime K) (j : ℕ) : MeasurableSet (localQuotientTail hC v j) := by
  rw [localQuotientTail_iUnion]
  exact MeasurableSet.iUnion (fun i => localQuotientStratum_measurable hC hS v (j+i))

theorem localQuotientProbability_summable (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun v : FinitePrime K => (localWeightedProbability hC s v).real
      (localQuotientTail hC v 1)) := by
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _
    ((weightedLocalTail_summable hC hs').mul_left 4)
  intro v
  have hh := localWeightedProbability_event_le hC hS hs hs' v _ (localQuotientTail_measurable hC hS v 1)
  have htail : HasSum (fun j => localDensity hC v (j+1))
      ((localPairHaar v).real (localQuotientTail hC v 1)) := by
    simpa only [Nat.add_comm 1] using localDensity_tail_hasSum hC hS v 1
  have h := htail.summable.tsum_le_tsum
    (fun j => localDensity_le_weighted hC hs v (j+1))
    ((summable_nat_add_iff 1).mpr (weightedLocalDensity_summable hC hs' v))
  rw [htail.tsum_eq] at h
  change (localPairHaar v).real (localQuotientTail hC v 1) ≤ weightedLocalTail hC s v at h
  linarith

theorem finiteProductLaw_ae_finite_quotient (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ∀ᵐ x ∂finiteProductLaw hC s, {v : FinitePrime K | x v ∈ localQuotientTail hC v 1}.Finite := by
  let := finitePrime_countable (K := K)
  let (v : FinitePrime K) := localWeightedProbability_isProbability hC hS hs hs' v
  let A := fun v : FinitePrime K => {x : (w : FinitePrime K) → LocalIntegers w × LocalIntegers w |
    x v ∈ localQuotientTail hC v 1}
  apply ae_finite_setOfPred_mem (s := A)
  have he (v : FinitePrime K) : finiteProductLaw hC s (A v) =
      localWeightedProbability hC s v (localQuotientTail hC v 1) :=
    (measurePreserving_eval_infinitePi (localWeightedProbability hC s) v).measure_preimage
      (localQuotientTail_measurable hC hS v 1).nullMeasurableSet
  simp_rw [he]
  have hf := ENNReal.ofReal_tsum_of_nonneg
    (fun v => measureReal_nonneg (μ := localWeightedProbability hC s v) (s := localQuotientTail hC v 1))
    (localQuotientProbability_summable hC hS hs hs')
  simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hf
  rw [← hf]
  exact ENNReal.ofReal_ne_top

end SelmerRank
