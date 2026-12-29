import SelmerRank.LocalIdealSeries
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def localWeightFunction (hC : LocalConductorInput K) (s : ℝ) (v : FinitePrime K)
    (p : LocalIntegers v × LocalIntegers v) : ℝ≥0∞ :=
  ∑' j : ℕ, (localQuotientStratum hC v j).indicator
    (fun _ => ENNReal.ofReal (primeNorm v^(s*(j:ℝ)))) p

theorem localWeightFunction_measurable (hC : LocalConductorInput K)
    (hs : LocalConductorStability hC) (s : ℝ) (v : FinitePrime K) :
    Measurable (localWeightFunction hC s v) := by
  apply Measurable.tsum
  intro j
  exact measurable_const.indicator (localQuotientStratum_measurable hC hs v j)

def weightedLocalMeasure (hC : LocalConductorInput K) (s : ℝ) (v : FinitePrime K) :
    Measure (LocalIntegers v × LocalIntegers v) :=
  (localPairHaar v).withDensity (localWeightFunction hC s v)

theorem weightedLocalMeasure_apply (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (s : ℝ) (v : FinitePrime K) (A : Set (LocalIntegers v × LocalIntegers v)) (hA : MeasurableSet A) :
    weightedLocalMeasure hC s v A =
      ∑' j : ℕ, ENNReal.ofReal (primeNorm v^(s*(j:ℝ))) *
        localPairHaar v (localQuotientStratum hC v j ∩ A) := by
  rw [weightedLocalMeasure,withDensity_apply _ hA]
  unfold localWeightFunction
  rw [lintegral_tsum]
  · congr 1
    funext j
    rw [lintegral_indicator (localQuotientStratum_measurable hC hS v j),lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      Measure.restrict_apply (localQuotientStratum_measurable hC hS v j)]
  · intro j
    exact (measurable_const.indicator (localQuotientStratum_measurable hC hS v j)).aemeasurable

theorem weightedLocalMeasure_univ (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : s < 1) (v : FinitePrime K) :
    weightedLocalMeasure hC s v univ = ENNReal.ofReal (weightedLocalFactor hC s v) := by
  rw [weightedLocalMeasure_apply hC hS s v univ MeasurableSet.univ,weightedLocalFactor,
    ENNReal.ofReal_tsum_of_nonneg (weightedLocalDensity_nonneg hC s v) (weightedLocalDensity_summable hC hs v)]
  congr 1
  funext j
  rw [Set.inter_univ,weightedLocalDensity,ENNReal.ofReal_mul (Real.rpow_nonneg (primeNorm_pos v).le _),
    localDensity,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

def localWeightedProbability (hC : LocalConductorInput K) (s : ℝ) (v : FinitePrime K) :
    Measure (LocalIntegers v × LocalIntegers v) :=
  (ENNReal.ofReal (weightedLocalFactor hC s v))⁻¹ • weightedLocalMeasure hC s v

theorem localWeightedProbability_isProbability (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (v : FinitePrime K) :
    IsProbabilityMeasure (localWeightedProbability hC s v) := by
  refine ⟨?_⟩
  rw [localWeightedProbability,Measure.smul_apply,smul_eq_mul,weightedLocalMeasure_univ hC hS hs']
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (weightedLocalFactor_pos hC hS hs hs' v)) ENNReal.ofReal_ne_top

theorem weightedLocalMeasure_support (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (s : ℝ) (v : FinitePrime K) :
    weightedLocalMeasure hC s v (localQuotientTail hC v 0)ᶜ = 0 := by
  have hm := MeasurableSet.iUnion (fun j => localQuotientStratum_measurable hC hS v (0+j))
  rw [← localQuotientTail_iUnion hC v 0] at hm
  rw [weightedLocalMeasure_apply hC hS s v _ hm.compl]
  have he (j : ℕ) : localQuotientStratum hC v j ∩ (localQuotientTail hC v 0)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hp.2 ⟨hp.1.1,hp.1.2.1,Nat.zero_le _⟩
  simp [he]

theorem weightedLocalProbability_support (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (s : ℝ) (v : FinitePrime K) :
    ∀ᵐ p ∂localWeightedProbability hC s v, localPrimitive v p ∧ localForm v p ≠ 0 := by
  rw [ae_iff]
  have he : {p | ¬ (localPrimitive v p ∧ localForm v p ≠ 0)} = (localQuotientTail hC v 0)ᶜ := by
    ext p
    simp [localQuotientTail]
  rw [he,localWeightedProbability,Measure.smul_apply,weightedLocalMeasure_support hC hS s v,smul_zero]

/-- The actual finite-place factor of H eq:law, after normalization. -/
def finiteProductLaw (hC : LocalConductorInput K) (s : ℝ) :
    Measure ((v : FinitePrime K) → LocalIntegers v × LocalIntegers v) :=
  Measure.infinitePi (localWeightedProbability hC s)

theorem finiteProductLaw_probability (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : IsProbabilityMeasure (finiteProductLaw hC s) := by
  let (v : FinitePrime K) := localWeightedProbability_isProbability hC hS hs hs' v
  unfold finiteProductLaw
  infer_instance

theorem finiteProductLaw_cylinder (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (S : Finset (FinitePrime K))
    (A : (v : FinitePrime K) → Set (LocalIntegers v × LocalIntegers v))
    (hA : ∀ v ∈ S, MeasurableSet (A v)) :
    finiteProductLaw hC s ((S : Set (FinitePrime K)).pi A) =
      ∏ v ∈ S, localWeightedProbability hC s v (A v) := by
  let (v : FinitePrime K) := localWeightedProbability_isProbability hC hS hs hs' v
  exact Measure.infinitePi_pi _ hA

end SelmerRank
