import SelmerRank.HigherBadPairs

/-! Average the union of exceptional layers using measurable majorants.
A point may have several witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherRecord

variable {G R X V Y Z J I : Type} [Group G] [MulAction G V] [Group R] [MulAction R X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [SMulInvariantMeasure G G μ]
    {F : Set G} (hF : IsFundamentalDomain Γ F μ)

include hF in
theorem bad_layer_average [Fintype J] [Nonempty J] (Δ : Subgroup R) (t : Finset I) (P : J → I → X → Prop)
    (A : ℝ)
    (hP : ∀ j i, i ∈ t → Finite (modelOrbits Δ (P j i)) ∧ (Nat.card (modelOrbits Δ (P j i)):ℝ) ≤ A)
    (r : J → I → V) (M : ℝ≥0∞)
    (hs : ∀ j i, i ∈ t → Finite (stabilizer G (r j i)) ∧ (Nat.card (stabilizer G (r j i)):ℝ≥0∞) ≤ M)
    (W : Set G) (hW : MeasurableSet W)
    (φ : X → V) (hφ : Function.Injective φ)
    (hm : ∀ x y, x ∈ MulAction.orbit Δ y → φ x ∈ MulAction.orbit Γ (φ y))
    (hrep : ∀ j i, i ∈ t → ∀ x, P j i x → φ x ∈ MulAction.orbit G (r j i))
    (p : Y → X) (hp : Function.Injective p)
    (z : Y → Z) (hz : Function.Injective z)
    (L : Set Z) (hL : L.Finite) (B : Set G) (S : G → Finset Y)
    (h : ∀ g ∈ F ∩ B, ∀ y ∈ S g, z y ∈ L ∨ ∃ j, ∃ i ∈ t, P j i (p y) ∧
      ∃ w ∈ W, φ (p y) = g • (w • r j i)) :
    ∃ E : G → ℝ≥0∞, Measurable E ∧ (∀ g ∈ F ∩ B, ((S g).card:ℝ≥0∞) ≤ E g) ∧
      (∫⁻ g in F ∩ B, E g ∂μ) ≤ (Fintype.card J:ℝ≥0∞)*
        ((L.ncard:ℝ≥0∞)*μ F + (t.card:ℝ≥0∞)*ENNReal.ofReal A*M*μ W⁻¹) := by
  let Q (j : J) (g : G) := (S g).filter fun y => g ∈ F ∩ B ∧
    (z y ∈ L ∨ ∃ i ∈ t, P j i (p y) ∧ ∃ w ∈ W, φ (p y) = g • (w • r j i))
  have hh (j : J) := pair_orbit_average Γ μ hF Δ I t (P j) A (hP j) (r j) M (hs j)
    W hW φ hφ hm (hrep j) p hp Z z hz L hL (Q j)
    (fun g _ y hy => (Finset.mem_filter.mp hy).2.2)
  choose E he hcard hi using hh
  refine ⟨fun g => ∑ j, E j g,Finset.measurable_sum _ fun j _ => he j,?_,?_⟩
  · intro g hg
    have hsub : S g ⊆ Finset.univ.biUnion (fun j => Q j g) := by
      intro y hy
      rcases h g hg y hy with hl|⟨j,hj⟩
      · obtain ⟨j⟩ := (inferInstance : Nonempty J)
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hy,hg,Or.inl hl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hy,hg,Or.inr hj⟩⟩
    have hsum := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    refine (Nat.cast_le.mpr hsum).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hcard j g hg.1
  · refine (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl).trans ?_
    rw [lintegral_finsetSum _ (fun j _ => he j)]
    exact (Finset.sum_le_sum (fun j _ => hi j)).trans_eq (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end SelmerRank.HigherRecord
