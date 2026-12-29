import SelmerRank.ArchShapePositive
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set MeasurableSpace
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem conductorCoordinate_mass_all (t : ℝ) :
    conductorCoordinateLaw (Iio t) = ENNReal.ofReal ((max 0 (min 1 t))^(5/6:ℝ)) := by
  by_cases ht : t ≤ 0
  · rw [min_eq_right (ht.trans zero_le_one),max_eq_left ht,Real.zero_rpow (by norm_num),ENNReal.ofReal_zero]
    apply le_antisymm _ bot_le
    exact (measure_mono (Iio_subset_Iio ht)).trans (by rw [conductorCoordinate_interval_mass le_rfl zero_le_one,Real.zero_rpow (by norm_num),ENNReal.ofReal_zero]; exact le_rfl)
  · by_cases hu : t ≤ 1
    · rw [min_eq_right hu,max_eq_right (le_of_not_ge ht),conductorCoordinate_interval_mass (le_of_not_ge ht) hu]
    · rw [min_eq_left (le_of_not_ge hu),max_eq_right zero_le_one,Real.one_rpow,ENNReal.ofReal_one]
      apply le_antisymm (by simpa only [measure_univ] using (measure_mono (μ := conductorCoordinateLaw) (subset_univ (Iio t))))
      have h := measure_mono (μ := conductorCoordinateLaw) (Iio_subset_Iio (le_of_not_ge hu))
      rwa [conductorCoordinate_interval_mass zero_le_one le_rfl,Real.one_rpow,ENNReal.ofReal_one] at h

def archRadialCoordinate (Z : ℝ) (p : ArchPair K) : ℝ × ArchPair K :=
  (archPairHeight p/Z,archShape p)

theorem archRadialCoordinate_measurable (Z : ℝ) :
    Measurable (archRadialCoordinate (K := K) Z) :=
  (archPairHeight_continuous.measurable.div_const _).prodMk archShape_measurable

theorem archRadialCoordinate_law (Z : ℝ) (hZ : 0 < Z) :
    Measure.map (archRadialCoordinate (K := K) Z) (volume.restrict (archShell Z univ)) =
      (ENNReal.ofReal (Z^(5/6:ℝ)) • conductorCoordinateLaw).prod (shapeMeasure K) := by
  let := shapeMeasure_finite (K := K)
  let μ : Measure ℝ := ENNReal.ofReal (Z^(5/6:ℝ)) • conductorCoordinateLaw
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  let span : μ.FiniteSpanningSetsIn (range Iio) := {
    set := fun i => Iio (i:ℝ)
    set_mem := fun i => mem_range_self _
    finite := fun i => measure_lt_top _ _
    spanning := by
      ext x
      simp only [mem_iUnion,mem_Iio,mem_univ,iff_true]
      exact exists_nat_gt x }
  symm
  apply Measure.prod_eq_generateFrom
    ((borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm)
    generateFrom_measurableSet isPiSystem_Iio isPiSystem_measurableSet span
    (shapeMeasure K).toFiniteSpanningSetsIn
  rintro _ ⟨t,rfl⟩ U hU
  change MeasurableSet U at hU
  rw [Measure.map_apply (archRadialCoordinate_measurable Z) (measurableSet_Iio.prod hU),
    Measure.restrict_apply ((measurableSet_Iio.prod hU).preimage (archRadialCoordinate_measurable Z))]
  change _ = μ (Iio t) * shapeMeasure K U
  rw [show μ (Iio t) = ENNReal.ofReal (Z^(5/6:ℝ))*conductorCoordinateLaw (Iio t) from rfl,
    conductorCoordinate_mass_all]
  by_cases ht : t ≤ 0
  · have he : archRadialCoordinate Z ⁻¹' (Iio t ×ˢ U) ∩ archShell Z univ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hl : archPairHeight p/Z < t := hp.1.1
      exact (not_lt_of_ge (div_nonneg (archPairHeight_nonneg p) hZ.le)) (hl.trans_le ht)
    rw [he,measure_empty,min_eq_right (ht.trans zero_le_one),max_eq_left ht,
      Real.zero_rpow (by norm_num),ENNReal.ofReal_zero,mul_zero,zero_mul]
  · have ht' := lt_of_not_ge ht
    let w := min 1 t
    have hw : 0 < w := lt_min zero_lt_one ht'
    have he : archRadialCoordinate Z ⁻¹' (Iio t ×ˢ U) ∩ archShell Z univ = archShell (Z*w) U := by
      ext p
      constructor
      · rintro ⟨hp,h⟩
        have hl : archPairHeight p/Z < t := hp.1
        have hl' := (div_lt_iff₀ hZ).mp hl
        refine ⟨h.1,?_,hp.2⟩
        dsimp [w]
        rw [mul_min_of_nonneg _ _ hZ.le,mul_one]
        exact lt_min h.2.1 (by rwa [mul_comm] at hl')
      · rintro ⟨hp,hlt,hU'⟩
        dsimp [w] at hlt
        rw [mul_min_of_nonneg _ _ hZ.le,mul_one,lt_min_iff] at hlt
        exact ⟨⟨(div_lt_iff₀ hZ).mpr (by simpa [mul_comm] using hlt.2),hU'⟩,hp,hlt.1,mem_univ _⟩
    rw [he,archShell_volume _ (mul_pos hZ hw) hU,max_eq_right hw.le,
      Real.mul_rpow hZ.le hw.le,ENNReal.ofReal_mul (Real.rpow_nonneg hZ.le _)]

theorem archVariable_volume (Z : ℝ) (hZ : 0 < Z) (T : ArchPair K → ℝ) (hT : Measurable T) :
    volume {p : ArchPair K | archDomain p ∧ archPairHeight p < Z ∧ archPairHeight p < T (archShape p)} =
      ∫⁻ q, ENNReal.ofReal ((max 0 (min Z (T q)))^(5/6:ℝ)) ∂shapeMeasure K := by
  let := shapeMeasure_finite (K := K)
  let U : Set (ℝ × ArchPair K) := {x | x.1 < T x.2/Z}
  have hU : MeasurableSet U := measurableSet_lt measurable_fst ((hT.comp measurable_snd).div_const _)
  have he : archRadialCoordinate Z ⁻¹' U ∩ archShell Z univ =
      {p : ArchPair K | archDomain p ∧ archPairHeight p < Z ∧ archPairHeight p < T (archShape p)} := by
    ext p
    simp only [mem_inter_iff,mem_preimage,U,mem_ofPred_eq,archRadialCoordinate,archShell,mem_univ,and_true]
    rw [div_lt_div_iff_of_pos_right hZ]
    tauto
  rw [← he,← Measure.restrict_apply (hU.preimage (archRadialCoordinate_measurable Z)),
    ← Measure.map_apply (archRadialCoordinate_measurable Z) hU,archRadialCoordinate_law Z hZ,
    Measure.prod_apply_symm hU]
  apply lintegral_congr
  intro q
  change (ENNReal.ofReal (Z^(5/6:ℝ)) • conductorCoordinateLaw) (Iio (T q/Z)) = _
  rw [Measure.smul_apply,smul_eq_mul,conductorCoordinate_mass_all,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.mul_rpow hZ.le (le_max_left _ _),mul_max_of_nonneg _ _ hZ.le,mul_zero,
    mul_min_of_nonneg _ _ hZ.le,mul_one,show Z * (T q/Z) = T q by field_simp]

end SelmerRank
