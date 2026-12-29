import SelmerRank.ArchShapeMoment

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace NumberField.mixedEmbedding MeasureTheory Set
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem archShell_mono {s t : ℝ} (hst : s ≤ t) (U : Set (ArchPair K)) :
    archShell s U ⊆ archShell t U := by
  intro p hp
  exact ⟨hp.1,hp.2.1.trans_le hst,hp.2.2⟩

theorem archAnnulus_shape_map :
    Measure.map archShape (volume.restrict (archAnnulus : Set (ArchPair K))) =
      ENNReal.ofReal ((2:ℝ)^(5/6:ℝ)-1) • shapeMeasure K := by
  let := shapeMeasure_finite (K := K)
  ext U hU
  rw [Measure.map_apply archShape_measurable hU,Measure.restrict_apply
    (hU.preimage archShape_measurable),Measure.smul_apply,smul_eq_mul]
  have he : archShape ⁻¹' U ∩ archAnnulus = archShell 2 U \ archShell 1 U := by
    ext p
    simp only [mem_inter_iff,mem_preimage,archAnnulus,mem_sdiff,archShell,mem_ofPred_eq,mem_univ,and_true]
    tauto
  rw [he,measure_sdiff (archShell_mono (by norm_num) U)
    (archShell_measurable _ hU).nullMeasurableSet,
    archShell_volume 2 (by norm_num) hU,archShell_volume 1 (by norm_num) hU,Real.one_rpow,
    ENNReal.ofReal_one,one_mul]
  · calc
      _ = (ENNReal.ofReal ((2:ℝ)^(5/6:ℝ))-1)*shapeMeasure K U := by
        rw [ENNReal.sub_mul,one_mul]
        exact fun _ _ => measure_ne_top _ _
      _ = _ := by rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity : (0:ℝ) ≤ 1)]
  · rw [archShell_volume 1 (by norm_num) hU,Real.one_rpow,ENNReal.ofReal_one,one_mul]
    exact measure_ne_top _ _

theorem archShape_ratio (p : ArchPair K) (hp : archRegular p) :
    archRatio (archShape p) = archRatio p :=
  radialDilation_ratio _ (inv_pos.mpr (archPairHeight_pos p hp)) p

theorem shapeMeasure_negativeMoment (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∫⁻ p, ENNReal.ofReal ((archRatio p)^(-σ)) ∂shapeMeasure K < ∞ := by
  let f : ArchPair K → ℝ≥0∞ := fun p => ENNReal.ofReal ((archRatio p)^(-σ))
  have hf : Measurable f := (archRatio_measurable.pow_const _).ennreal_ofReal
  have he : (∫⁻ p in (archAnnulus : Set (ArchPair K)), f (archShape p) ∂volume) =
      ∫⁻ p in (archAnnulus : Set (ArchPair K)), f p ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem archAnnulus_measurable] with p hp
    exact congrArg (fun x : ℝ => ENNReal.ofReal (x^(-σ))) (archShape_ratio p (archAnnulus_mem p hp).1.1)
  rw [← lintegral_map hf archShape_measurable,archAnnulus_shape_map,lintegral_smul_measure] at he
  have hfin := archAnnulus_negativeMoment (K := K) σ hσ hσ'
  change (∫⁻ p in (archAnnulus : Set (ArchPair K)), f p ∂volume) < ∞ at hfin
  rw [← he] at hfin
  have hpos : 0 < ENNReal.ofReal ((2:ℝ)^(5/6:ℝ)-1) := by
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num)))
  by_contra! hn
  have htop : (∫⁻ p, f p ∂shapeMeasure K) = ∞ := top_le_iff.mp hn
  rw [htop,smul_eq_mul,ENNReal.mul_top hpos.ne'] at hfin
  exact lt_irrefl _ hfin

end SelmerRank
