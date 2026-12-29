import SelmerRank.QuarticLocalFieldHaar

/-! A finite-place patch in full local-field coordinates. Both the
measure comparison and the action formula are localized to the stated
open domain. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.HigherLocalPatch
variable {K : Type} [Field K] [NumberField K]

structure Patch (v : FinitePrime K) (m n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G)
    (act : G → (Fin n → LocalField v) → Fin n → LocalField v)
    (chartAction : (Fin m → LocalField v) → (Fin n → LocalField v) → Fin n → LocalField v) where
  D : Set (Fin m → LocalField v)
  patch : (Fin m → LocalField v) → G
  open_D : IsOpen D
  zero_mem : 0 ∈ D
  origin : patch 0 = 1
  inj : InjOn patch D
  cont : ContinuousOn patch D
  opened : ∀ S, IsOpen S → S ⊆ D → IsOpen (patch '' S)
  mass : ∀ S, S ⊆ D → μ (patch '' S) = localFieldVectorHaar v m S
  action : ∀ t ∈ D, ∀ x, act (patch t)⁻¹ x = chartAction t x

namespace Patch
variable {v : FinitePrime K} {m n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] {μ : Measure G}
  {act : G → (Fin n → LocalField v) → Fin n → LocalField v}
  {chartAction : (Fin m → LocalField v) → (Fin n → LocalField v) → Fin n → LocalField v}

/-- Extend a chart by the identity away from its domain. -/
def ofOpenEmbedding {X : Type} [TopologicalSpace X]
    (f : X → Fin m → LocalField v) (g : X → G)
    (hf : Topology.IsOpenEmbedding f) (hg : Topology.IsOpenEmbedding g)
    (z : X) (hfz : f z = 0) (hgz : g z = 1)
    (hm : ∀ S, μ (g '' S) = localFieldVectorHaar v m (f '' S))
    (ha : ∀ t x, act (g t)⁻¹ x = chartAction (f t) x) :
    Patch v m n G μ act chartAction := by
  let p := Function.extend f g (fun _ => 1)
  have hp (t : X) : p (f t) = g t := hf.injective.extend_apply _ _ _
  have he (S : Set (Fin m → LocalField v)) (hs : S ⊆ range f) :
      p '' S = g '' (f ⁻¹' S) := by
    rw [← show p ∘ f = g from funext hp,Set.image_comp,Set.image_preimage_eq_of_subset hs]
  refine ⟨range f,p,hf.isOpen_range,⟨z,hfz⟩,by rw [←hfz,hp,hgz],?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    rw [hp,hp] at h
    exact congrArg f (hg.injective h)
  · rw [←Set.image_univ,hf.isInducing.continuousOn_image_iff,show p ∘ f = g from funext hp]
    exact hg.continuous.continuousOn
  · intro S hS hs
    rw [he S hs]
    exact hg.isOpenMap _ (hS.preimage hf.continuous)
  · intro S hs
    rw [he S hs,hm,Set.image_preimage_eq_of_subset hs]
  · rintro _ ⟨t,rfl⟩ x
    rw [hp,ha]

end Patch

variable {v : FinitePrime K} {m n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] {μ : Measure G}
  {act : G → (Fin n → LocalField v) → Fin n → LocalField v}
  {chartAction : (Fin m → LocalField v) → (Fin n → LocalField v) → Fin n → LocalField v}

theorem map_restrict [BorelSpace G] (P : Patch v m n G μ act chartAction)
    (S : Set (Fin m → LocalField v)) (hs : S ⊆ P.D) (hS : MeasurableSet S) :
    Measure.map P.patch ((localFieldVectorHaar v m).restrict S) = μ.restrict (P.patch '' S) := by
  ext T hT
  rw [Measure.map_apply_of_aemeasurable ((P.cont.mono hs).aemeasurable hS) hT,
    Measure.restrict_apply' hS,Measure.restrict_apply hT,
    ←P.mass _ (Set.inter_subset_right.trans hs),Set.inter_comm (P.patch ⁻¹' T),
    Set.image_inter_preimage,Set.inter_comm]

end SelmerRank.HigherLocalPatch
