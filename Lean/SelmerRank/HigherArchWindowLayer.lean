import SelmerRank.HigherArchActualArea
import SelmerRank.HigherArchLayerSum
import SelmerRank.HigherArchInverse

/-! The inverse-orbit area controls the positive multiplicity layers for
a fixed rescaling and an arbitrary outer translation. -/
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

def inverseWindow (h : G) (W : Set G) := (fun u => h * u) ⁻¹' W⁻¹

theorem inverse_window_measure [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (W : Set G) (hW : MeasurableSet W)
    (hInv : μ W⁻¹ = μ W) (h : G) :
    MeasurableSet (inverseWindow h W) ∧ μ (inverseWindow h W) = μ W :=
  ⟨(measurable_inv hW).preimage (measurable_const.mul measurable_id),
    (measure_preimage_mul μ h W⁻¹).trans hInv⟩

theorem translated_count {X Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (e : Y → Y) (he : MeasurableEmbedding e) (hm : MeasurePreserving e μ μ)
    (f : X → Y) (T : Set X) :
    (∫⁻ y, HigherWeilFiberVolume.count (e ∘ f) T y ∂μ) =
      ∫⁻ y, HigherWeilFiberVolume.count f T y ∂μ := by
  rw [← hm.map_eq, he.lintegral_map, hm.map_eq]
  congr 1
  funext y
  unfold HigherWeilFiberVolume.count
  congr 2
  ext x
  exact and_congr Iff.rfl he.injective.eq_iff

variable [MulAction G (Vectors K d)]

def branchWindow (S : OrbitSections K d) (h g : G) (W : Set G) (D : Set (ArchPair K)) (j : ℕ) :=
  {x : Index d K → ℝ | ∃ z ∈ D,
    (j:ℕ∞) ≤ {w ∈ W | x = vectorCoords (g • (w • (h • sectionAt S z)))}.encard}

theorem window_layer_count (S : OrbitSections K d) (h g : G) (W : Set G) (D : Set (ArchPair K))
    (e : (Index d K → ℝ) → (Index d K → ℝ))
    (he : ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (g • x))
    (j : ℕ) (x : Index d K → ℝ) (hx : x ∈ branchWindow S h g W D j) :
    (j:ℕ∞) ≤ {u ∈ inverseWindow h W ×ˢ D | (e ∘ inverseOrbit S) u = x}.encard := by
  obtain ⟨z,hz,hw⟩ := hx
  obtain ⟨w,hw,hi⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hw
  apply (Set.le_encard_iff_exists_fin_injective _ _).mpr
  refine ⟨fun i => (h⁻¹ * (w i)⁻¹,z),fun i => ?_,fun i j hij => ?_⟩
  · refine ⟨⟨?_,hz⟩,?_⟩
    · change (h * (h⁻¹ * (w i)⁻¹))⁻¹ ∈ W
      simpa using (hw i).1
    · change e (vectorCoords ((h⁻¹ * (w i)⁻¹)⁻¹ • sectionAt S z)) = x
      rw [he,_root_.mul_inv_rev,inv_inv,inv_inv,mul_smul]
      exact (hw i).2.symm
  · exact hi (inv_injective (mul_left_cancel (congrArg Prod.fst hij)))


theorem branch_layer_bound (S : OrbitSections K d) (h g : G) (W : Set G)
    (D : Set (ArchPair K)) (n : ℕ)
    (hA : ∀ j : Fin n, MeasurableSet (branchWindow S h g W D (j.val+1)))
    (hlinear : ∃ e : (Index d K → ℝ) ≃L[ℝ] (Index d K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (g • x)) :
    ENNReal.ofReal (∑ j : Fin n, volume.real (branchWindow S h g W D (j.val+1))) ≤
      ∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit S) (inverseWindow h W ×ˢ D) y ∂volume := by
  obtain ⟨e,hm,he⟩ := hlinear
  rw [← translated_count volume e e.toHomeomorph.toMeasurableEquiv.measurableEmbedding hm]
  refine layer_volume volume n _ hA _ (fun x => ?_)
  let E := {u ∈ inverseWindow h W ×ˢ D | (e ∘ inverseOrbit S) u = x}
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (layer_count E n)
  by_cases hx : x ∈ branchWindow S h g W D (j.val+1)
  · rw [indicator_of_mem hx, ite_eq_left (window_layer_count S h g W D e he _ x hx)]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact zero_le

theorem branch_window_bound (S : OrbitSections K d) (h g : G) (W : Set G)
    (D : Set (ArchPair K)) (n : ℕ) (hn : 0 < n)
    (hA : ∀ j : Fin n, MeasurableSet (branchWindow S h g W D (j.val+1)))
    (hlinear : ∃ e : (Index d K → ℝ) ≃L[ℝ] (Index d K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (g • x))
    (L : ℝ≥0∞)
    (harea : (∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit S)
      (inverseWindow h W ×ˢ D) y ∂volume) ≤ L) :
    ENNReal.ofReal (∑ j : Fin n, (n:ℝ)⁻¹ * volume.real (branchWindow S h g W D (j.val+1))) ≤
      (n:ℝ≥0∞)⁻¹ * L := by
  rw [← Finset.mul_sum,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_left ((branch_layer_bound S h g W D n hA hlinear).trans harea) zero_le


abbrev BranchFour (K : Type) [Field K] [NumberField K] :=
  Σ σ : ArchSectionLabels K, ArchSectionIndex σ

abbrev LayerFour (K : Type) [Field K] [NumberField K] :=
  Σ s : BranchFour K, Fin (branchCount s.1)

abbrev LayerFive (K : Type) [Field K] [NumberField K] :=
  Fin (5^Module.finrank ℚ K)

def windowFour (h : BranchFour K → QuadricWeilBeta.Arch K)
    (g : QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K))
    (D : Set (ArchPair K)) (j : LayerFour K) :=
  branchWindow (sectionsFour j.1.1 j.1.2) (h j.1) g W (signBase D j.1.1) (j.2.val+1)

def windowFive (h g : PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K))
    (D : Set (ArchPair K)) (j : LayerFive K) :=
  branchWindow (sectionsFive K) h g W D (j.val+1)

theorem window_four_volume (hW : WeilPGL2Input K)
    (h : BranchFour K → QuadricWeilBeta.Arch K) (g : QuadricWeilBeta.Arch K)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (D : Set (ArchPair K)) (hD : MeasurableSet D) (hr : ∀ p ∈ D, archRegular p)
    (hA : ∀ j, MeasurableSet (windowFour h g W D j)) :
    ENNReal.ofReal (∑ j : LayerFour K, (branchCount j.1.1:ℝ)⁻¹ * volume.real (windowFour h g W D j)) ≤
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
  refine le_trans ?_ (branch_total D hD hr _ U ?_)
  · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) measureReal_nonneg)]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) measureReal_nonneg)]
    exact Finset.sum_le_sum fun b _ => branch_window_bound (sectionsFour σ b) (h ⟨σ,b⟩) g W (signBase D σ) (branchCount σ) (branch_pos σ)
      (fun j => hA ⟨⟨σ,b⟩,j⟩) (output_four_linear g) _ le_rfl
  · intro σ b
    obtain ⟨hI,e⟩ := inverse_window_measure _ W hw.measurableSet (QuadricWeilBeta.gauge_inv hW W) (h ⟨σ,b⟩)
    refine (actual_area_four hW σ b _ (hI.prod (hD.inter
      ((tupleBase_measurable σ).preimage mixedPair_measurable))) (fun x hx => hx.2.2)).trans_eq ?_
    rw [Measure.prod_prod,e,mul_assoc]
    rfl

theorem window_five_volume (hW : WeilPGL2Input K)
    (h g : PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (D : Set (ArchPair K)) (hD : MeasurableSet D)
    (hA : ∀ j, MeasurableSet (windowFive h g W D j)) :
    ENNReal.ofReal (∑ j : LayerFive K, ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹ * volume.real (windowFive h g W D j)) ≤
      ENNReal.ofReal ((PfaffianWeilBeta.gauge K W).toReal *
        ‖HigherWeilLocalFactor.scalar PfaffianWeilSection.sectionJacobian 5‖ ^ Module.finrank ℚ K) * volume D := by
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let := PfaffianWeilTopology.group_borel_global (K:=K)
  let : (PfaffianWeilBeta.gauge K).IsHaarMeasure := PfaffianWeilBeta.gauge_haar hW
  rw [← area_scalar _ 5 _ (by decide) _ _ hw.measure_lt_top.ne]
  obtain ⟨hI,e⟩ := inverse_window_measure _ W hw.measurableSet (PfaffianWeilBeta.gauge_inv hW W) h
  refine (branch_window_bound (sectionsFive K) h g W D (5^Module.finrank ℚ K) (by positivity) hA (output_five_linear g) _
    (actual_area_five hW _ (hI.prod hD))).trans_eq ?_
  rw [Measure.prod_prod,e,Nat.cast_pow,Nat.cast_ofNat]

end SelmerRank.HigherSiegel
