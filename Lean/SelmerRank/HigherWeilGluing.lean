import SelmerRank.HigherWeilIntegralWeight

/-! Disintegration of an open family of orbits. A countable subcover
of the orbit charts is made disjoint by Borel restrictions on the base.
The sum is indexed by the actual classes in each fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Topology
open scoped Classical ENNReal

namespace SelmerRank.HigherWeilGluing

variable {X Z Q : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) (p : X → Z) (q : X → Q) (w : Q → ℝ≥0∞) (k : ℝ≥0∞)

def fiber (S : Set X) (z : Z) : Set Q := q '' (S ∩ p ⁻¹' {z})

def weight (S : Set X) (z : Z) : ℝ≥0∞ := ∑' r : fiber p q S z, w r.val

structure Window where
  S : Set X
  T : Set Z
  σ : Z → X
  opened : IsOpen S
  base : MeasurableSet T
  chart : ContinuousOn σ T
  recovers : ∀ z ∈ T, p (σ z) = z
  mem : ∀ x, x ∈ S ↔ p x ∈ T ∧ q x = q (σ (p x))
  borel : Measurable (T.indicator (fun z => w (q (σ z))))
  mass : ∀ D ⊆ T, MeasurableSet D →
    μ (S ∩ p ⁻¹' D) = k * ∫⁻ z in D, w (q (σ z)) ∂ν

variable {μ ν p q w k}

namespace Window
variable (A : ℕ → Window μ ν p q w k)

def piece (i : ℕ) := disjointed (fun j => (A j).S) i
def basePiece (i : ℕ) := (A i).T ∩ (A i).σ ⁻¹' piece A i
def contribution (i : ℕ) := (basePiece A i).indicator (fun z => w (q ((A i).σ z)))

theorem piece_sub (i : ℕ) : piece A i ⊆ (A i).S := disjointed_subset _ i

theorem piece_disjoint : Pairwise fun i j => Disjoint (piece A i) (piece A j) :=
  disjoint_disjointed _

theorem pieces : (⋃ i, piece A i) = ⋃ i, (A i).S := iUnion_disjointed

theorem piece_measurable [BorelSpace X] (i : ℕ) : MeasurableSet (piece A i) :=
  MeasurableSet.disjointed (fun i => (A i).opened.measurableSet) i

theorem piece_congr (i : ℕ) {x y : X} (hp : p x = p y) (hq : q x = q y) :
    x ∈ piece A i ↔ y ∈ piece A i := by
  have hh (j : ℕ) : x ∈ (A j).S ↔ y ∈ (A j).S := by
    rw [(A j).mem,(A j).mem,hp,hq]
  simp only [piece,disjointed_apply,Finset.sup_eq_iSup,Set.iSup_eq_iUnion,
    mem_sdiff,mem_iUnion,hh]

theorem piece_eq (i : ℕ) : piece A i = (A i).S ∩ p ⁻¹' basePiece A i := by
  ext x
  constructor
  · intro hx
    have hm := piece_sub A i hx
    obtain ⟨ht,he⟩ := ((A i).mem x).mp hm
    exact ⟨hm,ht,(piece_congr A i ((A i).recovers _ ht).symm he).mp hx⟩
  · rintro ⟨hm,ht,he⟩
    exact (piece_congr A i ((A i).recovers _ ht).symm (((A i).mem x).mp hm).2).mpr he

variable [Nonempty Z] [BorelSpace X] [BorelSpace Z]

theorem base_measurable (i : ℕ) : MeasurableSet (basePiece A i) := by
  have h : Measurable ((A i).T.piecewise (A i).σ (fun _ => (A i).σ (p ((A i).σ (Classical.arbitrary Z))))) :=
    (A i).chart.measurable_piecewise continuousOn_const (A i).base
  convert (A i).base.inter ((piece_measurable A i).preimage h) using 1
  ext z
  by_cases hz : z ∈ (A i).T <;> simp [basePiece,hz]

theorem contribution_measurable (i : ℕ) : Measurable (contribution A i) := by
  have he := (A i).borel.indicator (base_measurable A i)
  rwa [Set.indicator_indicator,Set.inter_eq_self_of_subset_left
    (show basePiece A i ⊆ (A i).T from inter_subset_left)] at he

omit [Nonempty Z] [BorelSpace X] [BorelSpace Z] in
theorem weight_eq (S : Set X) (hS : S = ⋃ i, (A i).S) (z : Z) :
    weight p q w S z = ∑' i, contribution A i z := by
  let I := {i | z ∈ basePiece A i}
  have hm (i : I) : (A i).σ z ∈ piece A i := i.property.2
  have he (i : I) : p ((A i).σ z) = z := (A i).recovers z i.property.1
  let f : I → fiber p q S z := fun i => ⟨q ((A i).σ z),(A i).σ z,
    ⟨by rw [hS,←pieces]; exact mem_iUnion.mpr ⟨i,hm i⟩,he i⟩,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Subtype.ext
      by_contra h
      have hq : q ((A i).σ z) = q ((A j).σ z) := congrArg Subtype.val hij
      exact Set.disjoint_left.mp (piece_disjoint A h) (hm i)
        ((piece_congr A j.val ((he i).trans (he j).symm) hq).mpr (hm j))
    · rintro ⟨_,x,⟨hx,hp⟩,rfl⟩
      rw [hS,←pieces] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [piece_eq] at hi
      change p x = z at hp
      subst z
      exact ⟨⟨i,hi.2⟩,Subtype.ext (((A i).mem x).mp hi.1).2.symm⟩
  rw [weight,←(Equiv.ofBijective f hf).tsum_eq]
  change (∑' i : I, w (q ((A i).σ z))) = _
  rw [tsum_subtype I
    (fun i => w (q ((A i).σ z)))]
  apply tsum_congr
  intro i
  simp only [I,contribution,Set.indicator,mem_ofPred_eq]

theorem piece_mass (i : ℕ) (D : Set Z) (hD : MeasurableSet D) :
    μ (piece A i ∩ p ⁻¹' D) = k * ∫⁻ z in D, contribution A i z ∂ν := by
  have hb := base_measurable A i
  rw [piece_eq,inter_assoc,←Set.preimage_inter,
    (A i).mass _ (inter_subset_left.trans (show basePiece A i ⊆ (A i).T from inter_subset_left))
      (hb.inter hD),contribution,lintegral_indicator hb,Measure.restrict_restrict hb]

theorem sum_mass (hp : Measurable p) (S : Set X) (hS : S = ⋃ i, (A i).S) :
    Measurable (weight p q w S) ∧ ∀ D, MeasurableSet D →
      μ (S ∩ p ⁻¹' D) = k * ∫⁻ z in D, weight p q w S z ∂ν := by
  have hw : weight p q w S = (fun z => ∑' i, contribution A i z) := funext (weight_eq A S hS)
  rw [hw]
  refine ⟨Measurable.tsum (contribution_measurable A),?_⟩
  intro D hD
  have hu : S ∩ p ⁻¹' D = ⋃ i, piece A i ∩ p ⁻¹' D := by
    rw [←Set.iUnion_inter,pieces,hS]
  have hd : Pairwise (fun i j => Disjoint (piece A i ∩ p ⁻¹' D) (piece A j ∩ p ⁻¹' D)) :=
    (piece_disjoint A).mono fun _ _ => Disjoint.mono inter_subset_left inter_subset_left
  rw [hu,measure_iUnion hd (fun i => (piece_measurable A i).inter (hD.preimage hp)),
    lintegral_tsum (fun i => (contribution_measurable A i).aemeasurable),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => piece_mass A i D hD

end Window

variable [Nonempty Z] [BorelSpace X] [BorelSpace Z] [SecondCountableTopology X]

theorem disintegrate (hp : Measurable p) (S : Set X)
    (cover : ∀ x ∈ S, ∃ A : Window μ ν p q w k, x ∈ A.S ∧ A.S ⊆ S) :
    IsOpen S ∧ Measurable (weight p q w S) ∧
      (μ.restrict S).map p = k • ν.withDensity (weight p q w S) := by
  have hm : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨A,ha,hb⟩ := cover x hx
    exact ⟨_,hb,A.opened,ha⟩
  refine ⟨hm,?_⟩
  rcases S.eq_empty_or_nonempty with rfl|hne
  · have he : weight p q w ∅ = 0 := by
      funext z
      simp [weight,fiber]
    rw [he]
    exact ⟨measurable_const,by simp⟩
  have : Nonempty S := hne.to_subtype
  choose A ha hb using fun x : S => cover x x.property
  obtain ⟨u,hu⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    (fun x => (A x).S) (fun x => (A x).opened)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ha ⟨x,hx⟩⟩)
  have hs : S = ⋃ i, (A (u i)).S := Set.Subset.antisymm hu (iUnion_subset fun i => hb (u i))
  obtain ⟨h₁,h₂⟩ := Window.sum_mass (A ∘ u) hp S hs
  refine ⟨h₁,?_⟩
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply hp hD,Measure.restrict_apply (hD.preimage hp),inter_comm,
    h₂ _ hD,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hD]

end SelmerRank.HigherWeilGluing
