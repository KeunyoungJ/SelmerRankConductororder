import SelmerRank.WeilBeta

/-! The archimedean Haar measure is specified by the integral finite slice.
A countable double-coset decomposition suffices, even at infinite covolume. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace SelmerRank.WeilBeta
variable {G A B : Type} [Group G] [Group A] [Group B]
  [MeasurableSpace A] [MeasurableSpace B]
  {δ : G →* A × B} {U : Subgroup B} {β : Classes δ U → B}

def archMeasure (μ : Measure (A × B)) (U : Subgroup B) : Measure A :=
  (μ.restrict (Prod.snd ⁻¹' (U : Set B))).map Prod.fst

omit [Group A] in
theorem archMeasure_apply (μ : Measure (A × B)) (U : Subgroup B) {S : Set A}
    (hS : MeasurableSet S) : archMeasure μ U S = μ (S ×ˢ (U : Set B)) := by
  rw [archMeasure,Measure.map_apply measurable_fst hS,Measure.restrict_apply (measurable_fst hS)]
  rfl

variable [TopologicalSpace A] [IsTopologicalGroup A] [BorelSpace A]
  [TopologicalSpace B] [IsTopologicalGroup B] [BorelSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B]

instance archMeasure_left (μ : Measure (A × B)) [μ.IsMulLeftInvariant] (U : Subgroup B) :
    (archMeasure μ U).IsMulLeftInvariant := by
  constructor
  intro a
  ext S hS
  rw [Measure.map_apply (measurable_const_mul a) hS,
    archMeasure_apply _ _ (measurable_const_mul a hS),archMeasure_apply _ _ hS,
    ←measure_preimage_mul μ (a,1) (S ×ˢ (U : Set B))]
  congr 1
  ext p
  simp only [mem_prod,mem_preimage,Prod.fst_mul,Prod.snd_mul,one_mul]

theorem archMeasure_haar (μ : Measure (A × B)) [μ.IsHaarMeasure]
    (ho : IsOpen (U : Set B)) (hc : IsCompact (U : Set B)) [T1Space A] :
    (archMeasure μ U).IsHaarMeasure := by
  refine { lt_top_of_isCompact := ?_, toIsOpenPosMeasure := ⟨?_⟩ }
  · intro S hS
    rw [archMeasure_apply μ U hS.measurableSet]
    exact (hS.prod hc).measure_lt_top
  · intro S hS hn
    rw [archMeasure_apply μ U hS.measurableSet]
    exact (hS.prod ho).measure_ne_zero μ (hn.prod ⟨1,U.one_mem⟩)

omit [SecondCountableTopology A] in
theorem slice_mass (μ : Measure (A × B)) [μ.IsMulLeftInvariant] (U : Subgroup B)
    (b : B) {S : Set A} (hS : MeasurableSet S) :
    μ (S ×ˢ slice U b) = archMeasure μ U S := by
  rw [archMeasure_apply _ _ hS,←measure_preimage_mul μ (1,b) (S ×ˢ (U : Set B))]
  congr 1
  ext p
  simp only [slice,mem_prod,mem_preimage,Prod.fst_mul,Prod.snd_mul,one_mul]

omit [SecondCountableTopology A] in
theorem domain_mass (μ : Measure (A × B)) [μ.IsMulLeftInvariant]
    (ho : IsOpen (U : Set B)) (hβ : ∀ q, classOf δ U (β q) = q)
    {F : Classes δ U → Set A} (hm : ∀ q, MeasurableSet (F q)) :
    μ (domain U β F) = ∑' q, archMeasure μ U (F q) := by
  let := countable δ ho
  have hd : Pairwise (Function.onFun Disjoint (fun q => F q ×ˢ slice U (β q))) := by
    intro q r hqr
    exact Set.disjoint_left.mpr fun _ hz hw =>
      Set.disjoint_left.mp (disjoint hβ hqr) hz.2 hw.2
  rw [domain,measure_iUnion hd (fun q => (hm q).prod (slice_open ho _).measurableSet)]
  exact tsum_congr fun q => slice_mass μ U _ (hm q)

variable [T1Space A] [T1Space B]

theorem covolume_of_reps (μ : Measure (A × B)) [μ.IsMulLeftInvariant]
    (hδ : Function.Injective (arch δ)) [DiscreteTopology δ.range]
    (ho : IsOpen (U : Set B)) (hc : IsCompact (U : Set B))
    (hβ : ∀ q, classOf δ U (β q) = q) :
    MeasureTheory.covolume δ.range (A × B) μ =
      ∑' q : Classes δ U, MeasureTheory.covolume (lattice δ U (β q)) A (archMeasure μ U) := by
  let := countable δ ho
  let : Countable δ.range := countable_of_Lindelof_of_discrete
  have h (q : Classes δ U) : ∃ S : Set A, MeasurableSet S ∧
      ∀ x : A, ∃! t : lattice δ U (β q), t.val*x ∈ S := by
    let Γ := lattice δ U (β q)
    let := lattice_discrete δ hc (β q)
    obtain ⟨V,hV,hcov,hsep⟩ := discreteSubgroup_countable_windows Γ
    exact ⟨_,subgroupFundamentalSet_measurable Γ V hV,
      subgroupFundamentalSet_existsUnique Γ V hcov hsep⟩
  choose F hm hu using h
  have hd : MeasurableSet (domain U β F) :=
    MeasurableSet.iUnion fun q => (hm q).prod (slice_open ho _).measurableSet
  have hfund : IsFundamentalDomain δ.range (domain U β F) μ := by
    apply IsFundamentalDomain.mk' hd.nullMeasurableSet
    intro z
    obtain ⟨g,hg,he⟩ := domain_exact hδ hβ hu z
    refine ⟨⟨_,g,rfl⟩,hg,?_⟩
    rintro ⟨_,a,rfl⟩ ha
    exact Subtype.ext (congrArg δ (he a ha))
  rw [hfund.covolume_eq_volume _,domain_mass μ ho hβ hm]
  apply tsum_congr
  intro q
  let := lattice_discrete δ hc (β q)
  let : Countable (lattice δ U (β q)) := countable_of_Lindelof_of_discrete
  have hf : IsFundamentalDomain (lattice δ U (β q)) (F q) (archMeasure μ U) :=
    IsFundamentalDomain.mk' (hm q).nullMeasurableSet (hu q)
  exact (hf.covolume_eq_volume _).symm

theorem covolume_eq (μ : Measure (A × B)) [μ.IsMulLeftInvariant]
    (hδ : Function.Injective (arch δ)) [DiscreteTopology δ.range]
    (ho : IsOpen (U : Set B)) (hc : IsCompact (U : Set B)) :
    MeasureTheory.covolume δ.range (A × B) μ =
      ∑' q : Classes δ U, MeasureTheory.covolume (lattice δ U (representative q)) A
        (archMeasure μ U) :=
  covolume_of_reps μ hδ ho hc class_representative

end SelmerRank.WeilBeta
