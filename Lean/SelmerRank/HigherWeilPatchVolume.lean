import SelmerRank.HigherWeilChartVolume
import SelmerRank.HigherLocalPatch

/-! Transfer of the local change of variables from additive chart
parameters to the actual group quotient and the two invariants. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 3600
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Matrix Filter Metric Topology
open scoped Classical NumberField Topology ENNReal NNReal

namespace SelmerRank.HigherWeilPatchVolume
open HigherWeilDerivative HigherWeilChartVolume HigherLocalPatch

section Topology

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace G]

theorem transfer {B : Set X} {C : Set Y} {p : X → G} (hB : IsOpen B) (hC : IsOpen C)
    (hp : IsOpenEmbedding (B.domRestrict p)) {f : G × Y → Z} (e : (X × Y) ≃ₜ Z)
    (he : EqOn e (f ∘ Prod.map p id) (B ×ˢ C)) :
    InjOn f ((p '' B) ×ˢ C) ∧ ContinuousOn f ((p '' B) ×ˢ C) ∧
      ∀ S ⊆ (p '' B) ×ˢ C, IsOpen S → IsOpen (f '' S) := by
  let q := Prod.map (B.domRestrict p) (id : Y → Y)
  let r := Prod.map (Subtype.val : B → X) (id : Y → Y)
  let A := (univ : Set B) ×ˢ C
  have hq : IsOpenEmbedding q := hp.prodMap .id
  have hr : IsOpenEmbedding r := hB.isOpenEmbedding_subtypeVal.prodMap .id
  have ha : IsOpen A := isOpen_univ.prod hC
  have him : q '' A = (p '' B) ×ˢ C := by
    unfold q A
    rw [Set.prodMap_image_prod,Set.image_id]
    have hc : B.domRestrict p '' univ = p '' B := by
      change (p ∘ Subtype.val) '' (univ : Set B) = _
      rw [Set.image_comp,Set.image_univ,Subtype.range_val]
    rw [hc]
  have hcomp : EqOn (e ∘ r) (f ∘ q) A := fun x hx =>
    he (show r x ∈ B ×ˢ C from ⟨x.1.property,hx.2⟩)
  rw [←him]
  refine ⟨?_,hq.isInducing.continuousOn_image_iff.mpr
    ((e.continuous.comp hr.continuous).continuousOn.congr hcomp.symm),?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg q ((e.injective.comp hr.injective)
      ((hcomp hx).trans (hxy.trans (hcomp hy).symm)))
  · intro S hS ho
    have hpre : IsOpen (A ∩ q ⁻¹' S) := ha.inter (ho.preimage hq.continuous)
    have heq : q '' (A ∩ q ⁻¹' S) = S := by
      rw [Set.image_inter_preimage,Set.inter_eq_self_of_subset_right hS]
    rw [←heq,←Set.image_comp,←Set.EqOn.image_eq (hcomp.mono inter_subset_left)]
    exact (e.isOpenMap.comp hr.isOpenMap) _ hpre

end Topology

variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K} {m n : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
local notation "F" => LocalField v

def orbit (act : G → (Fin n → F) → Fin n → F)
    (σ : (Fin 2 → F) → Fin n → F) (y : G × (Fin 2 → F)) := act y.1⁻¹ (σ y.2)

structure OnBox (v : FinitePrime K) (μ : Measure G)
    (f : G × (Fin 2 → LocalField v) → Fin n → LocalField v) (c : LocalField v) (B : Set G) (C : Set (Fin 2 → LocalField v)) : Prop where
  inj : InjOn f (B ×ˢ C)
  cont : ContinuousOn f (B ×ˢ C)
  opened : ∀ S ⊆ B ×ˢ C, IsOpen S → IsOpen (f '' S)
  mass : ∀ A ⊆ B, ∀ T ⊆ C,
    localFieldVectorHaar v n (f '' (A ×ˢ T)) = ENNReal.ofReal ‖c‖ * (μ A * localFieldVectorHaar v 2 T)

def Around (v : FinitePrime K) (μ : Measure G)
    (f : G × (Fin 2 → LocalField v) → Fin n → LocalField v) (c : LocalField v) (g : G) (z : Fin 2 → LocalField v) : Prop :=
  ∃ (B : Set G) (C : Set (Fin 2 → LocalField v)), IsOpen B ∧ IsCompact B ∧ g ∈ B ∧
    IsOpen C ∧ IsCompact C ∧ z ∈ C ∧ OnBox v μ f c B C

variable {μ : Measure G} {act : G → (Fin n → LocalField v) → Fin n → LocalField v}

theorem around_identity (P : Formula m n) (Q : HigherLocalPatch.Patch v m n G μ act (HigherWeilChartVolume.forward v P))
    (σ : (Fin 2 → F) → Fin n → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin n → F)) (hL : HasStrictFDerivAt σ L z)
    (U : Matrix (Fin n) (Fin 2) F) (hU : ∀ u, L u = U *ᵥ u)
    {c : F} (hc : (P.augment (σ z) U).det = c) (h₀ : c ≠ 0) :
    Around v μ (HigherWeilPatchVolume.orbit (v:=v) act σ) c 1 z := by
  have hmain := HigherWeilChartVolume.box v P σ z L hL U hU hc h₀
    (Q.open_D.mem_nhds Q.zero_mem) univ_mem
  obtain ⟨B,C,e,hB,hBc,hB₀,hBD,hC,hCc,hCz,_,he,hm⟩ := hmain
  have hp : IsOpenEmbedding (B.domRestrict Q.patch) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.mp (Q.cont.mono hBD))
      (fun x y h => Subtype.ext (Q.inj (hBD x.property) (hBD y.property) h)) ?_
    intro S hS
    change IsOpen ((Q.patch ∘ Subtype.val) '' S)
    rw [Set.image_comp]
    exact Q.opened _ (hB.isOpenEmbedding_subtypeVal.isOpenMap _ hS)
      ((Set.image_subset_range _ _).trans (by rw [Subtype.range_val]; exact hBD))
  have ha : EqOn e (HigherWeilPatchVolume.orbit (v:=v) act σ ∘ Prod.map Q.patch id) (B ×ˢ C) := by
    intro p h
    rw [he h]
    exact (Q.action p.1 (hBD h.1) (σ p.2)).symm
  obtain ⟨hi,hf,ho⟩ := HigherWeilPatchVolume.transfer hB hC hp e ha
  refine ⟨Q.patch '' B,C,Q.opened _ hB hBD,hBc.image_of_continuousOn (Q.cont.mono hBD),
    ⟨0,hB₀,Q.origin⟩,hC,hCc,hCz,hi,hf,ho,?_⟩
  intro A hA T hT
  let S := B ∩ Q.patch ⁻¹' A
  have hS : S ⊆ B := inter_subset_left
  have him : Q.patch '' S = A := by
    rw [show S = B ∩ Q.patch ⁻¹' A from rfl,Set.image_inter_preimage,
      Set.inter_eq_self_of_subset_right hA]
  have hprod : Prod.map Q.patch id '' (S ×ˢ T) = A ×ˢ T := by
    rw [Set.prodMap_image_prod,him,Set.image_id]
  have heq : e '' (S ×ˢ T) = HigherWeilPatchVolume.orbit (v:=v) act σ '' (A ×ˢ T) := by
    rw [(ha.mono (Set.prod_mono hS hT)).image_eq,Set.image_comp,hprod]
  rw [←heq,hm,Measure.prod_prod,←him,Q.mass _ (hS.trans hBD)]

theorem around_translate [IsTopologicalGroup G] [MeasurableMul G]
    [μ.IsMulRightInvariant] {σ : (Fin 2 → F) → Fin n → F} {z : Fin 2 → F} {c : F}
    (ha : ∀ g h x, act (g*h) x = act g (act h x))
    (h : Around v μ (orbit act σ) c 1 z)
    (g : G) (e : (Fin n → F) ≃ₜ (Fin n → F))
    (he : ∀ x, e x = act g⁻¹ x) (hm : ∀ S, localFieldVectorHaar v n (e '' S) =
      localFieldVectorHaar v n S) : Around v μ (orbit act σ) c g z := by
  obtain ⟨B,C,hB,hBc,hB₁,hC,hCc,hCz,H⟩ := h
  let r := Homeomorph.mulRight g
  let b := r.prodCongr (Homeomorph.refl (Fin 2 → F))
  let f := orbit act σ
  have hcomp : f = e ∘ f ∘ b.symm := by
    funext p
    change act p.1⁻¹ (σ p.2) = e (act (p.1 * g⁻¹)⁻¹ (σ p.2))
    rw [he,←ha,_root_.mul_inv_rev,inv_inv,inv_mul_cancel_left]
  have him : b.symm '' ((r '' B) ×ˢ C) = B ×ˢ C := by
    change Prod.map r.symm id '' ((r '' B) ×ˢ C) = _
    rw [Set.prodMap_image_prod,Set.image_id,Homeomorph.image_symm,Set.preimage_image_eq _ r.injective]
  have hb : MapsTo b.symm ((r '' B) ×ˢ C) (B ×ˢ C) := Set.mapsTo_iff_image_subset.mpr him.le
  refine ⟨r '' B,C,r.isOpenMap _ hB,hBc.image r.continuous,⟨1,hB₁,one_mul g⟩,
    hC,hCc,hCz,?_⟩
  change OnBox v μ f c _ _
  rw [hcomp]
  refine ⟨(e.injective.injOn.comp H.inj (mapsTo_univ _ _)).comp b.symm.injective.injOn hb,
    e.continuous.comp_continuousOn (H.cont.comp b.symm.continuous.continuousOn hb),?_,?_⟩
  · intro S hS ho
    rw [Set.image_comp,Set.image_comp]
    exact e.isOpenMap _ (H.opened _ ((image_mono hS).trans him.le) (b.symm.isOpenMap _ ho))
  · intro A hA T hT
    have hs : r.symm '' A ⊆ B := by
      rw [Homeomorph.image_symm]
      exact (Set.preimage_mono hA).trans (Set.preimage_image_eq _ r.injective).le
    have ht : μ (r.symm '' A) = μ A := by
      rw [Homeomorph.image_symm]
      exact measure_preimage_mul_right μ g A
    rw [Set.image_comp,Set.image_comp,hm]
    change localFieldVectorHaar v n (f '' (Prod.map r.symm id '' (A ×ˢ T))) = _
    rw [Set.prodMap_image_prod,Set.image_id,H.mass _ hs T hT,ht]

end SelmerRank.HigherWeilPatchVolume
