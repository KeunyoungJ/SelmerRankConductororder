import SelmerRank.FiniteLawSupport
import SelmerRank.MatchingLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

abbrev FiniteLocalSpace (K : Type) [Field K] [NumberField K] :=
  (v : FinitePrime K) → LocalIntegers v × LocalIntegers v

/-- The radial conductor coordinate has the law of U^(6/5) with U
uniform in the open unit interval. Its distribution is t^(5/6). -/
def unitIntervalLaw : Measure ℝ := volume.restrict (Ioo 0 1)

instance unitIntervalLaw_probability : IsProbabilityMeasure unitIntervalLaw :=
  ⟨by rw [unitIntervalLaw,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]; norm_num⟩

def conductorCoordinateLaw : Measure ℝ :=
  Measure.map (fun u : ℝ => u^(6/5:ℝ)) unitIntervalLaw

theorem conductorCoordinate_measurable : Measurable (fun u : ℝ => u^(6/5:ℝ)) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (6/5:ℝ))).measurable

instance conductorCoordinateLaw_probability : IsProbabilityMeasure conductorCoordinateLaw :=
  ⟨by rw [conductorCoordinateLaw,Measure.map_apply conductorCoordinate_measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem conductorCoordinate_positive :
    ∀ᵐ t ∂conductorCoordinateLaw, 0 < t ∧ t < 1 := by
  rw [conductorCoordinateLaw,ae_map_iff conductorCoordinate_measurable.aemeasurable measurableSet_Ioo]
  have h : ∀ᵐ u ∂unitIntervalLaw, u ∈ Ioo 0 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [h] with u hu
  exact ⟨Real.rpow_pos_of_pos hu.1 _,Real.rpow_lt_one (le_of_lt hu.1) hu.2 (by norm_num)⟩

theorem conductorCoordinate_interval_mass {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    conductorCoordinateLaw (Iio t) = ENNReal.ofReal (t^(5/6:ℝ)) := by
  rw [conductorCoordinateLaw,Measure.map_apply conductorCoordinate_measurable measurableSet_Iio,
    unitIntervalLaw,Measure.restrict_apply (measurableSet_Iio.preimage conductorCoordinate_measurable)]
  have he : (fun u : ℝ => u^(6/5:ℝ)) ⁻¹' Iio t ∩ Ioo 0 1 = Ioo 0 (t^(5/6:ℝ)) := by
    ext u
    constructor
    · rintro ⟨hu,hu'⟩
      refine ⟨hu'.1,?_⟩
      have hh := (Real.rpow_lt_rpow (Real.rpow_nonneg hu'.1.le _) hu (by norm_num : 0 < (5/6:ℝ)))
      rw [← Real.rpow_mul hu'.1.le,show (6/5:ℝ)*(5/6) = 1 by norm_num,Real.rpow_one] at hh
      exact hh
    · intro hu
      have hlt := Real.rpow_lt_rpow hu.1.le hu.2 (by norm_num : 0 < (6/5:ℝ))
      rw [← Real.rpow_mul ht,show (5/6:ℝ)*(6/5) = 1 by norm_num,Real.rpow_one] at hlt
      refine ⟨hlt,hu.1,hu.2.trans_le ?_⟩
      exact Real.rpow_le_one ht ht' (by norm_num)
  rw [he,Real.volume_Ioo,sub_zero]

def additiveLogMass (x : FiniteLocalSpace K) (v : FinitePrime K) : ℝ :=
  if x v ∈ localAdditiveRegion v ∧ v ∉ wildPlaces K then 2 * Real.log (primeNorm v) else 0

def limitAdditiveProduct (x : FiniteLocalSpace K) : ℝ :=
  Real.exp (∑' v, additiveLogMass x v)

theorem limitAdditiveProduct_measurable :
    Measurable (limitAdditiveProduct : FiniteLocalSpace K → ℝ) := by
  let := finitePrime_countable (K := K)
  apply Real.continuous_exp.measurable.comp
  apply Measurable.tsum
  intro v
  by_cases hv : v ∉ wildPlaces K
  · have hm : MeasurableSet {x : FiniteLocalSpace K | x v ∈ localAdditiveRegion v} :=
      (localAdditiveRegion_measurable v).preimage (measurable_pi_apply v)
    have he : (fun x : FiniteLocalSpace K => additiveLogMass x v) =
        {x : FiniteLocalSpace K | x v ∈ localAdditiveRegion v}.indicator (fun _ => 2*Real.log (primeNorm v)) := by
      funext x
      by_cases hx : x v ∈ localAdditiveRegion v
      · rw [additiveLogMass,ite_eq_left ⟨hx,hv⟩,Set.indicator_of_mem (s := {x : FiniteLocalSpace K | x v ∈ localAdditiveRegion v}) hx]
      · rw [additiveLogMass,ite_eq_right (fun h => hx h.1),Set.indicator_of_notMem (s := {x : FiniteLocalSpace K | x v ∈ localAdditiveRegion v}) hx]
    rw [he]
    exact measurable_const.indicator hm
  · have he : (fun x : FiniteLocalSpace K => additiveLogMass x v) = fun _ => (0:ℝ) := by
      funext x
      exact ite_eq_right (fun h => hv h.2)
    rw [he]
    exact measurable_const

theorem limitAdditiveProduct_pos (x : FiniteLocalSpace K) : 0 < limitAdditiveProduct x := Real.exp_pos _

theorem limitAdditiveProduct_eq (x : FiniteLocalSpace K)
    (hf : {v : FinitePrime K | x v ∈ localAdditiveRegion v}.Finite) :
    limitAdditiveProduct x =
      additiveProduct (hf.toFinset.filter (fun v => v ∉ wildPlaces K)) := by
  let S := hf.toFinset.filter (fun v => v ∉ wildPlaces K)
  have hSupp : Function.support (additiveLogMass x) ⊆ S := by
    intro v hv
    by_contra hn
    apply hv
    by_cases ha : x v ∈ localAdditiveRegion v ∧ v ∉ wildPlaces K
    · exact (hn (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr ha.1,ha.2⟩)).elim
    · exact ite_eq_right ha
  unfold limitAdditiveProduct
  rw [tsum_eq_sum (s := S) (fun v hv => by by_contra h; exact hv (hSupp h)),Real.exp_sum]
  unfold additiveProduct
  apply Finset.prod_congr rfl
  intro v hv
  have hh := Finset.mem_filter.mp hv
  have ha := hf.mem_toFinset.mp hh.1
  rw [additiveLogMass,ite_eq_left ⟨ha,hh.2⟩,mul_comm (2:ℝ),Real.exp_mul,Real.exp_log (primeNorm_pos v),Real.rpow_ofNat]

/-- The finite-place and radial factors of the limiting law. The
archimedean shape is independent and is not needed for the small event. -/
def conductorFiniteLaw (hC : LocalConductorInput K) : Measure (ℝ × FiniteLocalSpace K) :=
  conductorCoordinateLaw.prod (finiteProductLaw hC (5/6))

theorem conductorFiniteLaw_probability (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    IsProbabilityMeasure (conductorFiniteLaw hC) := by
  let := finiteProductLaw_probability hC hS (s := 5/6) (by norm_num) (by norm_num)
  unfold conductorFiniteLaw
  infer_instance

theorem conductorFiniteLaw_small_event (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (C : ℝ) (hC0 : 0 ≤ C) :
    Tendsto (fun Y : ℕ => (conductorFiniteLaw hC
      {x | x.1 < C*limitAdditiveProduct x.2 / ((Y:ℝ)+1)}).toReal) atTop (𝓝 0) := by
  let := conductorFiniteLaw_probability hC hS
  apply small_conductor_probability_tendsto (conductorFiniteLaw hC) Prod.fst
    (fun x => C*limitAdditiveProduct x.2) measurable_fst
    (measurable_const.mul (limitAdditiveProduct_measurable.comp measurable_snd))
    (fun x => mul_nonneg hC0 (limitAdditiveProduct_pos x.2).le)
  have h := conductorCoordinate_positive.mono (fun _ h => h.1)
  let := finiteProductLaw_probability hC hS (s := 5/6) (by norm_num) (by norm_num)
  exact (measurePreserving_fst (μ := conductorCoordinateLaw) (ν := finiteProductLaw hC (5/6))).quasiMeasurePreserving.ae h

end SelmerRank
