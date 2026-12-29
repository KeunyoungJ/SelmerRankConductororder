import SelmerRank.HigherArchWindowLayer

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


open MulAction
variable [MulAction G (Vectors K d)]

theorem branch_fiber_threshold (S : OrbitSections K d) (h g : G) (W : Set G)
    (D : Set (ArchPair K)) (e : (Index d K → ℝ) → (Index d K → ℝ))
    (he : ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (g • x))
    (hu : ∀ z ∈ D, ∀ z' ∈ D, ∀ a b : G, a • sectionAt S z = b • sectionAt S z' → z = z')
    (n : ℕ) (hn : 0 < n) (hc : ∀ z ∈ D, Nat.card (stabilizer G (sectionAt S z)) = n)
    (x : Index d K → ℝ) :
    let E := {u ∈ inverseWindow h W ×ˢ D | (e ∘ inverseOrbit S) u = x}
    E.encard ≤ n ∧ ∀ j : ℕ, 0 < j → (↑j ≤ E.encard ↔ x ∈ branchWindow S h g W D j) := by
  intro E
  have hr (u : G × ArchPair K) (hu' : u ∈ E) :
      vectorCoords (g • (u.1⁻¹ • sectionAt S u.2)) = x :=
    (he _).symm.trans hu'.2
  have hs (u : G × ArchPair K) (hu' : u ∈ E) (v : G × ArchPair K) (hv : v ∈ E) :
      u.2 = v.2 ∧ u.1⁻¹ • sectionAt S u.2 = v.1⁻¹ • sectionAt S v.2 := by
    have eq := (MulAction.injective g) ((coords d K).injective ((hr u hu').trans (hr v hv).symm) |> (tupleEquiv d K).symm.injective)
    exact ⟨hu _ hu'.1.2 _ hv.1.2 _ _ eq,eq⟩
  refine ⟨?_,fun j hj => ⟨fun hw => ?_,window_layer_count S h g W D e he j x⟩⟩
  · by_cases hz : E.Nonempty
    · obtain ⟨u,hu'⟩ := hz
      let T := (stabilizer G (sectionAt S u.2) : Set G)
      have hT : Nat.card ↥T = n := hc _ hu'.1.2
      let : Finite ↥T := Nat.finite_of_card_ne_zero (hT.trans_ne hn.ne')
      have ht : T.Finite := Set.toFinite _
      refine (Set.encard_le_encard_of_injOn (f:=fun v => u.1 * v.1⁻¹) ?_ ?_).trans_eq
        (ht.cast_ncard_eq.symm.trans (congrArg (Nat.cast : ℕ → ℕ∞) ((Nat.card_coe_set_eq T).symm.trans hT)))
      · intro v hv
        obtain ⟨hp,heq⟩ := hs v hv u hu'
        rw [hp] at heq
        change u.1 * v.1⁻¹ ∈ stabilizer G (sectionAt S u.2)
        rw [mem_stabilizer_iff,mul_smul,heq,smul_inv_smul]
      · intro v hv w hw eq
        exact Prod.ext (inv_injective (mul_left_cancel eq)) (hs v hv w hw).1
    · rw [Set.not_nonempty_iff_eq_empty.mp hz,encard_empty]
      exact zero_le
  · obtain ⟨u,hu',hi⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hw
    let i : Fin j := ⟨0,hj⟩
    refine ⟨(u i).2,(hu' i).1.2,(Set.le_encard_iff_exists_fin_injective _ _).mpr
      ⟨fun k => (h*(u k).1)⁻¹,fun k => ⟨(hu' k).1.1,?_⟩,fun k l eq => ?_⟩⟩
    · dsimp only
      rw [←(hs (u k) (hu' k) (u i) (hu' i)).1,_root_.mul_inv_rev,mul_smul,inv_smul_smul]
      exact (hr _ (hu' k)).symm
    · exact hi (Prod.ext (mul_left_cancel (inv_injective eq)) (hs _ (hu' k) _ (hu' l)).1)

theorem branch_layer_exact (S : OrbitSections K d) (h g : G) (W : Set G)
    (D : Set (ArchPair K)) (n : ℕ) (hn : 0 < n)
    (hA : ∀ j : Fin n, MeasurableSet (branchWindow S h g W D (j.val+1)))
    (hlinear : ∃ e : (Index d K → ℝ) ≃L[ℝ] (Index d K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (g • x))
    (hu : ∀ z ∈ D, ∀ z' ∈ D, ∀ a b : G, a • sectionAt S z = b • sectionAt S z' → z = z')
    (hc : ∀ z ∈ D, Nat.card (stabilizer G (sectionAt S z)) = n) :
    (∑ j : Fin n, volume (branchWindow S h g W D (j.val+1))) =
      ∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit S) (inverseWindow h W ×ˢ D) y ∂volume := by
  obtain ⟨e,hm,he⟩ := hlinear
  rw [← translated_count volume e e.toHomeomorph.toMeasurableEquiv.measurableEmbedding hm]
  simp_rw [←lintegral_indicator_one (hA _)]
  rw [← lintegral_finsetSum _ (fun j _ => (show Measurable (1 : (Index d K → ℝ) → ℝ≥0∞) from measurable_const).indicator (hA j))]
  apply lintegral_congr
  intro x
  let E := {u ∈ inverseWindow h W ×ˢ D | (e ∘ inverseOrbit S) u = x}
  obtain ⟨hb,hj⟩ := branch_fiber_threshold S h g W D e he hu n hn hc x
  change _ = (E.encard:ℝ≥0∞)
  have hfin := Set.finite_of_encard_le_coe hb
  have hN : E.ncard ≤ n := (Set.encard_le_coe_iff_finite_ncard_le.mp hb).2
  rw [←hfin.cast_ncard_eq,ENat.toENNReal_coe,←min_eq_right hN,←layer_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hj (j.val+1) (Nat.succ_pos _)
  rw [Set.indicator_apply,←h,←hfin.cast_ncard_eq,Nat.cast_le]
  split <;> rfl

theorem branch_window_exact (S : OrbitSections K d) (h g : G) (W : Set G)
    (D : Set (ArchPair K)) (n : ℕ) (hn : 0 < n)
    (hA : ∀ j : Fin n, MeasurableSet (branchWindow S h g W D (j.val+1)))
    (hlinear : ∃ e : (Index d K → ℝ) ≃L[ℝ] (Index d K → ℝ),
      MeasurePreserving e volume volume ∧
      ∀ x : Vectors K d, e (vectorCoords x) = vectorCoords (g • x))
    (hu : ∀ z ∈ D, ∀ z' ∈ D, ∀ a b : G, a • sectionAt S z = b • sectionAt S z' → z = z')
    (hc : ∀ z ∈ D, Nat.card (stabilizer G (sectionAt S z)) = n)
    (L : ℝ≥0∞) (hL : L ≠ ⊤)
    (harea : (∫⁻ y, HigherWeilFiberVolume.count (inverseOrbit S)
      (inverseWindow h W ×ˢ D) y ∂volume) = L) :
    ENNReal.ofReal (∑ j : Fin n, (n:ℝ)⁻¹ * volume.real (branchWindow S h g W D (j.val+1))) =
      (n:ℝ≥0∞)⁻¹ * L := by
  have hsum := (branch_layer_exact S h g W D n hn hA hlinear hu hc).trans harea
  rw [← Finset.mul_sum,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),←hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_toReal ?_
  exact ne_top_of_le_ne_top hL (hsum ▸ Finset.single_le_sum
    (f:=fun i : Fin n => volume (branchWindow S h g W D (i.val+1))) (fun _ _ => zero_le) (Finset.mem_univ j))

end SelmerRank.HigherSiegel

