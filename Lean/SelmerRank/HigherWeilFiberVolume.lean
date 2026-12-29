import SelmerRank.HigherWeilBoxMeasure

/-! Multiplicity in the local change of variables is the cardinal of
the actual fiber. The extended natural cardinal permits infinite fibers.
No separate choice of representatives is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilFiberVolume
open HigherWeilPatchVolume

section Multiplicity
variable {X Y : Type}

def count (f : X → Y) (S : Set X) (y : Y) : ℝ≥0∞ :=
  ↑({x ∈ S | f x = y}.encard)

theorem count_partition (f : X → Y) (S : Set X) (T : ℕ → Set X)
    (hS : S = ⋃ i, T i) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hi : ∀ i, InjOn f (T i)) :
    count f S = fun y => ∑' i, (f '' T i).indicator (fun _ => (1:ℝ≥0∞)) y := by
  funext y
  let I := {i | y ∈ f '' T i}
  let A := {x ∈ S | f x = y}
  choose x hx hf using fun i : I => (show ∃ z ∈ T i.val, f z = y from i.property)
  have ht (i : ℕ) : T i ⊆ S := hS.symm ▸ subset_iUnion T i
  let p : I → A := fun i => ⟨x i,ht i (hx i),hf i⟩
  have hp : Function.Bijective p := by
    constructor
    · intro i j hij
      apply Subtype.ext
      by_contra h
      have he : x i = x j := congrArg Subtype.val hij
      exact Set.disjoint_left.mp (hd h) (hx i) (he.symm ▸ hx j)
    · intro z
      obtain ⟨i,hi'⟩ := mem_iUnion.mp (hS ▸ z.property.1 : z.val ∈ ⋃ i, T i)
      let j : I := ⟨i,z.val,hi',z.property.2⟩
      exact ⟨j,Subtype.ext (hi i (hx j) hi' ((hf j).trans z.property.2.symm))⟩
  change (A.encard : ℝ≥0∞) = _
  rw [← Set.encard_congr (Equiv.ofBijective p hp),← ENNReal.tsum_set_one,
    tsum_subtype I (fun _ => (1:ℝ≥0∞))]
  apply tsum_congr
  intro i
  simp only [Set.indicator,I,Set.mem_ofPred_eq]

end Multiplicity

variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K} {n : ℕ}
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {μ : Measure G}
    {f : G × (Fin 2 → LocalField v) → Fin n → LocalField v} {c : LocalField v}
    {S : Set (G × (Fin 2 → LocalField v))}

theorem area (hS : MeasurableSet S) (h : ∀ x ∈ S, Around v μ f c x.1 x.2) :
    Measurable (count f S) ∧ MeasurableSet (f '' S) ∧
    (∫⁻ y, count f S y ∂localFieldVectorHaar v n) = ENNReal.ofReal ‖c‖ *
      (μ.prod (localFieldVectorHaar v 2)) S := by
  obtain ⟨T,hT,hd,hp⟩ := OnBox.partition hS h
  rw [count_partition f S T hT hd (fun i => (hp i).2.2.1),hT,Set.image_iUnion]
  refine ⟨Measurable.tsum (fun i => measurable_const.indicator (hp i).2.1),
    MeasurableSet.iUnion (fun i => (hp i).2.1),?_⟩
  rw [lintegral_tsum (fun i => (measurable_const.indicator (hp i).2.1).aemeasurable),
    measure_iUnion hd (fun i => (hp i).1),← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [lintegral_indicator (hp i).2.1,←(hp i).2.2.2]
  simp

theorem constant_fiber (hS : MeasurableSet S) (h : ∀ x ∈ S, Around v μ f c x.1 x.2)
    (d : ℝ≥0∞) (hd : ∀ y ∈ f '' S, count f S y = d) :
    d * localFieldVectorHaar v n (f '' S) = ENNReal.ofReal ‖c‖ *
      (μ.prod (localFieldVectorHaar v 2)) S := by
  obtain ⟨_,hm,he⟩ := area hS h
  have hh : count f S = (f '' S).indicator (fun _ => d) := by
    funext y
    by_cases hy : y ∈ f '' S
    · rw [Set.indicator_of_mem hy,hd y hy]
    · have he : {x ∈ S | f x = y} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x hx => hy ⟨x,hx.1,hx.2⟩)
      rw [Set.indicator_of_notMem hy,count,he]
      simp
  rw [←he,hh,lintegral_indicator hm]
  simp

end SelmerRank.HigherWeilFiberVolume
