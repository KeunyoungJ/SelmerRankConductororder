import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Group.Basic

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Classical Topology

namespace SelmerRank
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An open cover of one fiber of a continuous map on a compact domain
covers every fiber over a sufficiently small base neighborhood. -/
theorem compactFiber_open_cover [CompactSpace X] [T2Space Y] (f : X→Y)
    (hf : Continuous f) (y : Y) (A : Set X) (hA : IsOpen A)
    (h : f ⁻¹' {y}⊆A) : ∃ V : Set Y,IsOpen V ∧ y∈V ∧ f ⁻¹' V⊆A := by
  refine ⟨(f '' Aᶜ)ᶜ,(hf.isClosedMap _ hA.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (h he)
  · intro x hx
    by_contra h'
    exact hx ⟨x,h',rfl⟩

/-- An open set containing the image of a compact parameter fiber
contains all its nearby images simultaneously. -/
theorem compactFiber_image_persist (A : Set X) (hA : IsCompact A) (f : X×Y→Z)
    (hf : Continuous f) (y : Y) (B : Set Z) (hB : IsOpen B)
    (h : ∀ x∈A,f (x,y)∈B) :
    ∃ V : Set Y,IsOpen V ∧ y∈V ∧ ∀ x∈A,∀ z∈V,f (x,z)∈B := by
  have hs : A×ˢ({y}:Set Y)⊆f⁻¹' B := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    change z∈({y}:Set Y) at hz
    change f (x,z)∈B
    rw [Set.mem_singleton_iff.mp hz]
    exact h x hx
  obtain ⟨U,V,hU,hV,hAU,hyV,hUV⟩ :=
    generalized_tube_lemma hA isCompact_singleton (hB.preimage hf) hs
  exact ⟨V,hV,hyV rfl,fun x hx z hz=>hUV ⟨hAU hx,hz⟩⟩

/-- Disjoint compact orbit-arrival images remain disjoint under a
continuous deformation of both section parameters. -/
theorem compactFiber_images_disjoint_persist [T2Space Z]
    (A : Set X) (hA : IsCompact A) (B : Set X) (hB : IsCompact B)
    (f g : X×Y→Z) (hf : Continuous f) (hg : Continuous g) (y : Y)
    (h : ∀ x∈A,∀ x'∈B,f (x,y)≠g (x',y)) :
    ∃ V : Set Y,IsOpen V ∧ y∈V ∧
      ∀ x∈A,∀ x'∈B,∀ z∈V, f (x,z)≠g (x',z) := by
  let F : (X×X)×Y→(Z×Z) := fun p=>(f (p.1.1,p.2),g (p.1.2,p.2))
  have hF : Continuous F := (hf.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
    (hg.comp (continuous_fst.snd.prodMk continuous_snd))
  obtain ⟨V,hV,hy,hV'⟩ := compactFiber_image_persist (A×ˢB) (hA.prod hB) F hF y
    (Set.diagonal Z)ᶜ isClosed_diagonal.isOpen_compl (fun p hp=>h p.1 hp.1 p.2 hp.2)
  exact ⟨V,hV,hy,fun x hx x' hx' z hz=>hV' (x,x') ⟨hx,hx'⟩ z hz⟩

end SelmerRank
