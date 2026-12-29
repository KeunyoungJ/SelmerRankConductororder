import SelmerRank.WeilRestricted
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Countability and coordinate measurability for restricted products. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option Elab.async false
noncomputable section
open Filter Set TopologicalSpace MeasureTheory
open scoped Classical Topology

namespace SelmerRank.WeilRestricted

variable {ι : Type} [Countable ι] {G : ι → Type} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, SecondCountableTopology (G v)]
  (U : ∀ v, Subgroup (G v))

omit [Countable ι] [∀ v, SecondCountableTopology (G v)] in
theorem finite_outside (S : Finset ι) : (cofinite : Filter ι) ≤ 𝓟 (↑S : Set ι)ᶜ :=
  le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite

abbrev part (S : Finset ι) :=
  RestrictedProduct G (fun v => ↑(U v)) (𝓟 (↑S : Set ι)ᶜ)

def incl (S : Finset ι) : part U S → Space U :=
  RestrictedProduct.inclusion G (fun v => ↑(U v)) (finite_outside S)

omit [Countable ι] [∀ v, SecondCountableTopology (G v)] [∀ v, TopologicalSpace (G v)] in
theorem cover : ⋃ S : Finset ι, range (incl U S) = univ := by
  ext g
  let E := {v | g v ∈ U v}
  have hE : Eᶜ.Finite := g.2
  have he : (↑hE.toFinset : Set ι)ᶜ = E := by rw [Set.Finite.coe_toFinset,compl_compl]
  refine iff_of_true (mem_iUnion.mpr ⟨hE.toFinset,?_⟩) (mem_univ g)
  rw [incl,RestrictedProduct.range_inclusion]
  change ∀ᶠ v in 𝓟 (↑hE.toFinset : Set ι)ᶜ, g v ∈ U v
  rw [he,eventually_principal]
  exact fun _ h => h

theorem second_countable (h : ∀ v, IsOpen (U v : Set (G v))) :
    SecondCountableTopology (Space U) := by
  have hi (S : Finset ι) : Topology.IsOpenEmbedding (incl U S) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal h _
  let (S : Finset ι) : SecondCountableTopology (part U S) :=
    (RestrictedProduct.isEmbedding_coe_of_principal (R:=G) (A:=fun v => ↑(U v))
      (S:=(↑S : Set ι)ᶜ)).secondCountableTopology
  let (S : Finset ι) : SecondCountableTopology (range (incl U S)) :=
    (hi S).isEmbedding.toHomeomorph.symm.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (fun S => (hi S).isOpen_range) (cover U)

variable [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    [MeasurableSpace (Space U)] [BorelSpace (Space U)]
    {X : Type} [MeasurableSpace X]

theorem measurable_of_eval (h : ∀ v, IsOpen (U v : Set (G v))) {f : X → Space U}
    (hf : ∀ v, Measurable (fun x => f x v)) : Measurable f := by
  apply measurable_of_isOpen
  intro O hO
  have hc : f ⁻¹' O = ⋃ S : Finset ι, f ⁻¹' (O ∩ range (incl U S)) := by
    rw [← preimage_iUnion,← inter_iUnion,cover,inter_univ]
  rw [hc]
  apply MeasurableSet.iUnion
  intro S
  have hi : Topology.IsOpenEmbedding (incl U S) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal h _
  have ho : IsOpen (incl U S ⁻¹' O) := hO.preimage hi.continuous
  obtain ⟨P,hP,hPe⟩ := (RestrictedProduct.isEmbedding_coe_of_principal
    (R:=G) (A:=fun v => ↑(U v)) (S:=(↑S : Set ι)ᶜ)).isInducing.isOpen_iff.mp ho
  have he : f ⁻¹' (O ∩ range (incl U S)) =
      (fun x => (fun v => f x v)) ⁻¹' P ∩ ⋂ v : ι, {x | v ∈ S ∨ f x v ∈ U v} := by
    have hr (x : X) : f x ∈ range (incl U S) ↔ ∀ v, v ∈ S ∨ f x v ∈ U v := by
      rw [incl,RestrictedProduct.range_inclusion]
      change (∀ᶠ v in 𝓟 (↑S : Set ι)ᶜ, f x v ∈ U v) ↔ _
      simp [eventually_principal,imp_iff_not_or]
    ext x
    simp only [mem_preimage,mem_inter_iff,mem_iInter,mem_ofPred_eq,← hr]
    apply and_congr_left
    rintro ⟨y,hy⟩
    rw [← hy]
    change y ∈ incl U S ⁻¹' O ↔ (fun v => y v) ∈ P
    rw [← hPe]
    rfl
  rw [he]
  refine (hP.measurableSet.preimage (Measurable.of_eval hf)).inter (MeasurableSet.iInter ?_)
  intro v
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [hv,false_or]
    exact (h v).measurableSet.preimage (hf v)

end SelmerRank.WeilRestricted
