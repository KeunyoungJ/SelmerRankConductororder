import SelmerRank.HigherArchActualLower
import SelmerRank.HigherArchContinuous
import SelmerRank.HigherArchFiberCount
import SelmerRank.HigherArchWindowInvariant
import SelmerRank.HigherArchExactCard

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Set
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {G : Type} [Group G]


open HigherRecord HigherWeilNormalized

theorem section_four_unique (s : BranchFour K) (D : Set (ArchPair K)) :
    ∀ z ∈ signBase D s.1, ∀ z' ∈ signBase D s.1, ∀ a b : QuadricWeilBeta.Arch K,
      a • sectionAt (sectionsFour s.1 s.2) z = b • sectionAt (sectionsFour s.1 s.2) z' → z = z' := by
  intro z hz z' hz' a b he
  apply mixedPair_embedding.injective
  funext v
  rw [← section_invariant_four s z hz.2,←section_invariant_four s z' hz'.2,
    ←invFour_act (a v),←invFour_act (b v) (sectionAt _ z' v)]
  exact congrArg invFour (congrFun he v)

theorem section_five_unique (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (D : Set (ArchPair K)) :
    ∀ z ∈ D, ∀ z' ∈ D, ∀ a b : PfaffianWeilBeta.Arch K,
      a • sectionAt (sectionsFive K) z = b • sectionAt (sectionsFive K) z' → z = z' := by
  intro z _ z' _ a b he
  apply mixedPair_embedding.injective
  funext v
  rw [←section_invariant_five hD N₀ z,←section_invariant_five hD N₀ z',
    ←invFive_act hInv hD N₀ (a v),←invFive_act hInv hD N₀ (b v) (sectionAt _ z' v)]
  exact congrArg (invFive hD N₀) (congrFun he v)

theorem branch_total_exact
    (D : Set (ArchPair K)) (hD : MeasurableSet D) (hr : ∀ p ∈ D, archRegular p)
    (L : ℝ≥0∞) (U : ∀ σ : ArchSectionLabels K, ArchSectionIndex σ → ℝ≥0∞)
    (h : ∀ σ i, U σ i = L * volume (signBase D σ)) :
    (∑ σ, ∑ i, (branchCount σ:ℝ≥0∞)⁻¹ * U σ i) =
      ((4:ℝ≥0∞)^Module.finrank ℚ K)⁻¹ * (L * volume D) := by
  simp_rw [h,←Finset.sum_mul,branch_factor,←Finset.mul_sum,sign_sum D hD hr]

theorem window_four_exact (hW : WeilPGL2Input K)
    (h : BranchFour K → QuadricWeilBeta.Arch K) (g : QuadricWeilBeta.Arch K)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (D : Set (ArchPair K)) (hD : MeasurableSet D) (hr : ∀ p ∈ D, archRegular p)
    (hfin : volume D ≠ ⊤) (hA : ∀ j, MeasurableSet (windowFour h g W D j)) :
    ENNReal.ofReal (∑ j : LayerFour K, (branchCount j.1.1:ℝ)⁻¹ * volume.real (windowFour h g W D j)) =
      ENNReal.ofReal ((QuadricWeilBeta.gauge K W).toReal *
        ‖HigherWeilLocalFactor.scalar QuadricWeilCalibration.sectionJacobian 4‖ ^ Module.finrank ℚ K) * volume D := by
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let := QuadricWeilTopology.group_borel_global (K:=K)
  let : (QuadricWeilBeta.gauge K).IsHaarMeasure := QuadricWeilBeta.gauge_haar hW
  rw [← area_scalar _ 4 _ (by decide) _ _ hw.measure_lt_top.ne,← mul_assoc
    (ENNReal.ofReal _ ^ _) (QuadricWeilBeta.gauge K W)]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  let U (σ : ArchSectionLabels K) (b : ArchSectionIndex σ) :=
    ∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit (sectionsFour σ b))
      (inverseWindow (h ⟨σ,b⟩) W ×ˢ signBase D σ) y ∂volume
  refine Eq.trans ?_ (branch_total_exact D hD hr _ U ?_)
  · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) measureReal_nonneg)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) measureReal_nonneg)]
    exact Finset.sum_congr rfl fun b _ => branch_window_exact (sectionsFour σ b) (h ⟨σ,b⟩) g W (signBase D σ) (branchCount σ) (branch_pos σ)
      (fun j => hA ⟨⟨σ,b⟩,j⟩) (output_four_linear g)
      (section_four_unique ⟨σ,b⟩ _)
      (fun z hz => quadric_section_card_exact z σ hz.2 b) _
      (by
        obtain ⟨hI,e⟩ := inverse_window_measure _ W hw.measurableSet (QuadricWeilBeta.gauge_inv hW W) (h ⟨σ,b⟩)
        have ht := hI.prod (hD.inter ((tupleBase_measurable σ).preimage mixedPair_measurable))
        refine ne_top_of_le_ne_top ?_ (actual_area_four hW σ b _ ht (fun _ hx => hx.2.2))
        rw [Measure.prod_prod,e]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top hw.measure_lt_top.ne (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)))) rfl
  · intro σ b
    obtain ⟨hI,e⟩ := inverse_window_measure _ W hw.measurableSet (QuadricWeilBeta.gauge_inv hW W) (h ⟨σ,b⟩)
    have ht := hI.prod (hD.inter ((tupleBase_measurable σ).preimage mixedPair_measurable))
    have hs : ∀ x ∈ inverseWindow (h ⟨σ,b⟩) W ×ˢ signBase D σ, mixedPair x.2 ∈ tupleBase σ :=
      fun _ hx => hx.2.2
    refine (le_antisymm (actual_area_four hW σ b _ ht hs)
      (actual_area_lower_four hW σ b _ ht hs (inverse_four_continuous σ b _ hs))).trans ?_
    rw [Measure.prod_prod,e,mul_assoc]
    rfl

theorem window_five_exact (hW : WeilPGL2Input K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD₀ : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (h g : PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (D : Set (ArchPair K)) (hD : MeasurableSet D)
    (hr : ∀ p ∈ D, archRegular p) (hfin : volume D ≠ ⊤) (hA : ∀ j, MeasurableSet (windowFive h g W D j)) :
    ENNReal.ofReal (∑ j : LayerFive K, ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹ * volume.real (windowFive h g W D j)) =
      ENNReal.ofReal ((PfaffianWeilBeta.gauge K W).toReal *
        ‖HigherWeilLocalFactor.scalar PfaffianWeilSection.sectionJacobian 5‖ ^ Module.finrank ℚ K) * volume D := by
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let := PfaffianWeilTopology.group_borel_global (K:=K)
  let : (PfaffianWeilBeta.gauge K).IsHaarMeasure := PfaffianWeilBeta.gauge_haar hW
  rw [← area_scalar _ 5 _ (by decide) _ _ hw.measure_lt_top.ne]
  obtain ⟨hI,e⟩ := inverse_window_measure _ W hw.measurableSet (PfaffianWeilBeta.gauge_inv hW W) h
  refine (branch_window_exact (sectionsFive K) h g W D (5^Module.finrank ℚ K) (by positivity) hA (output_five_linear g)
    (section_five_unique hInv hD₀ N₀ D) (fun z hz => pfaffian_section_card_exact hInv hD₀ N₀ hB z (hr z hz)) _
    (by
      rw [Measure.prod_prod,e]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top hw.measure_lt_top.ne hfin))
    (le_antisymm (actual_area_five hW _ (hI.prod hD))
      (actual_area_lower_five hW _ (hI.prod hD) inverse_five_continuous.continuousOn))).trans ?_
  rw [Measure.prod_prod,e,Nat.cast_pow,Nat.cast_ofNat]

end SelmerRank.HigherSiegel

