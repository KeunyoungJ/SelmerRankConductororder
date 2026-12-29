import SelmerRank.CellMassNormalization

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem conductorCoordinate_Ico_real (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    conductorCoordinateLaw.real (Ico l u) = u^(5/6:ℝ)-l^(5/6:ℝ) := by
  have he : Ico l u = Iio u \ Iio l := by ext x; simp
  rw [he,measureReal_sdiff (Iio_subset_Iio hlu) measurableSet_Iio,Measure.real_def,Measure.real_def,
    conductorCoordinate_interval_mass (hl.trans hlu) hu,conductorCoordinate_interval_mass hl (hlu.trans hu),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (hl.trans hlu) _),ENNReal.toReal_ofReal (Real.rpow_nonneg hl _)]

theorem cellSpecial_subset_of_pos {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hp : 0 < (actualTwistCells R H hR Γ).mass i) :
    twistSpecialPrimes H Γ ⊆ i.1.1 := by
  have hn : limitCell R H Γ i ≠ ∅ := by
    intro he
    change 0 < (twistLimitLaw hC).real (limitCell R H Γ i) at hp
    rw [he,measureReal_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
  intro v hv
  have he := congrFun hx.2.2.1.2 v
  change localRecord hC (twistSpecialPrimes H Γ) x.2.2 v = recordValue i.1 v at he
  by_contra hv'
  simp [localRecord,hv,recordValue,hv'] at he

theorem cellMass_radial_normalized {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hS : twistSpecialPrimes H Γ ⊆ i.1.1)
    (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (he : radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 = Ico l u) :
    rawCentralConstant hC * (actualTwistCells R H hR Γ).mass i =
      cellUnweightedMass R H Γ i *
      ((u*recordQuotientNorm i.1)^(5/6:ℝ)-(l*recordQuotientNorm i.1)^(5/6:ℝ)) *
      (signedShapeMoment i.2.2.1).toReal/baseCovolume K := by
  have hm : (actualTwistCells R H hR Γ).mass i =
      conductorCoordinateLaw.real (Ico l u) *
      ((archMoment K (5/6))⁻¹ * signedShapeMoment i.2.2.1).toReal *
      (∏' v : FinitePrime K, localWeightedProbability hC (5/6) v (cellLocalEvent R H Γ i.1 i.2.1 v)).toReal := by
    change (twistLimitLaw hC).real (limitCell R H Γ i) = _
    rw [Measure.real_def,limitCell_mass_product R H hR Γ i,he,weightedShapeLaw_sign,ENNReal.toReal_mul,ENNReal.toReal_mul]
    rfl
  have hp : (archMoment K (5/6)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (archMoment_positive (K:=K) _).ne'
      (archMoment_finite (K:=K) (by norm_num : (0:ℝ)<5/6) (by norm_num)).ne).ne'
  rw [hm,conductorCoordinate_Ico_real l u hl hlu hu,ENNReal.toReal_mul,ENNReal.toReal_inv,
    rawCentralConstant,normalizedCentralConstant,Real.mul_rpow (hl.trans hlu) (recordQuotientNorm_pos i.1).le,
    Real.mul_rpow hl (recordQuotientNorm_pos i.1).le]
  have hh := cellUnweightedMass_normalization R H hR Γ i hS
  calc
    _ = ((∏' v : FinitePrime K, weightedLocalFactor hC (5/6) v) *
      (∏' v : FinitePrime K, localWeightedProbability hC (5/6) v (cellLocalEvent R H Γ i.1 i.2.1 v)).toReal) *
      (u^(5/6:ℝ)-l^(5/6:ℝ))*(signedShapeMoment i.2.2.1).toReal/baseCovolume K := by
      field_simp [hp]
    _ = _ := by rw [← hh]; ring

end SelmerRank
