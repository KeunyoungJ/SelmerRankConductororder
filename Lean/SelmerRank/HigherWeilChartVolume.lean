import SelmerRank.HigherWeilDerivative
import SelmerRank.HigherWeilLocalChange

/-! Coordinate-free statement of the finite-place chart formula on
a compact open rectangle around the identity and a section parameter.
The two index permutations preserve product Haar. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3600
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Matrix Filter Metric
open scoped Classical NumberField Topology ENNReal NNReal

namespace SelmerRank.HigherWeilChartVolume
open CubicLocalChange HigherWeilDerivative

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) {m n : ℕ}
local notation "F" => LocalField v

def source (m : ℕ) : (Axis m → F) ≃ₜ ((Fin m → F) × (Fin 2 → F)) :=
  Homeomorph.sumPiEquivProdPi (Fin m) (Fin 2) (fun _ => F)

def target (P : Formula m n) : (Axis m → F) ≃ₜ (Fin n → F) :=
  Homeomorph.piCongrLeft (Y:=fun _ => F) P.index

theorem source_mass (S : Set ((Fin m → F) × (Fin 2 → F))) :
    productHaar v (Axis m) ((source v m).symm '' S) =
      ((localFieldVectorHaar v m).prod (localFieldVectorHaar v 2)) S := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis m => F)
  have he : MeasurePreserving e (productHaar v (Axis m))
      ((localFieldVectorHaar v m).prod (localFieldVectorHaar v 2)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Axis m => localFieldHaar v)
  rw [Homeomorph.image_symm]
  exact he.measure_preimage_emb e.measurableEmbedding S

theorem target_mass (P : Formula m n) (S : Set (Axis m → F)) :
    localFieldVectorHaar v n (target v P '' S) = productHaar v (Axis m) S := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => F) P.index
  have he : MeasurePreserving e (productHaar v (Axis m)) (localFieldVectorHaar v n) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => localFieldHaar v) P.index
  change localFieldVectorHaar v n (e '' S) = _
  rw [←he.measure_preimage_emb e.measurableEmbedding,Set.preimage_image_eq _ e.injective]

def forward (P : Formula m n) (t : Fin m → F) (a : Fin n → F) : Fin n → F :=
  P.act (P.den t)⁻¹ t a

theorem forward_eq (P : Formula m n) (σ : (Fin 2 → F) → Fin n → F)
    (p : (Fin m → F) × (Fin 2 → F)) :
    target v P (P.chart σ ((source v m).symm p)) = forward v P p.1 (σ p.2) := by
  apply (target v P).symm.injective
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem box (P : Formula m n) (σ : (Fin 2 → F) → Fin n → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin n → F)) (hL : HasStrictFDerivAt σ L z)
    (U : Matrix (Fin n) (Fin 2) F) (hU : ∀ u, L u = U *ᵥ u)
    {c : F} (hc : (P.augment (σ z) U).det = c) (h₀ : c ≠ 0)
    {D : Set (Fin m → F)} (hD : D ∈ 𝓝 0) {T : Set (Fin 2 → F)} (hT : T ∈ 𝓝 z) :
    ∃ (B : Set (Fin m → F)) (C : Set (Fin 2 → F))
      (e : ((Fin m → F) × (Fin 2 → F)) ≃ₜ (Fin n → F)),
      IsOpen B ∧ IsCompact B ∧ 0 ∈ B ∧ B ⊆ D ∧
      IsOpen C ∧ IsCompact C ∧ z ∈ C ∧ C ⊆ T ∧
      EqOn e (fun p => forward v P p.1 (σ p.2)) (B ×ˢ C) ∧
      ∀ S, localFieldVectorHaar v n (e '' S) =
        ENNReal.ofReal ‖c‖ * ((localFieldVectorHaar v m).prod (localFieldVectorHaar v 2)) S := by
  obtain ⟨M,hM,hc'⟩ := P.calibrated σ z L hL U hU hc
  obtain ⟨r,e,hr,_,he,hm⟩ := HigherWeilLocalChange.near v hM (hc'.trans_ne h₀) univ_mem
  have hn : (source v m).symm ⁻¹' closedBall (base m z) r ∈ 𝓝 (0,z) :=
    (source v m).symm.continuous.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (base m z) hr)
  obtain ⟨B,hB,C,hC,hprod⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hD hB)
  obtain ⟨t,ht,ht'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hT hC)
  refine ⟨closedBall 0 s,closedBall z t,((source v m).symm.trans e).trans (target v P),
    IsUltrametricDist.isOpen_closedBall _ hs.ne',isCompact_closedBall _ _,mem_closedBall_self hs.le,
    hs'.trans inter_subset_left,IsUltrametricDist.isOpen_closedBall _ ht.ne',isCompact_closedBall _ _,
    mem_closedBall_self ht.le,ht'.trans inter_subset_left,?_,?_⟩
  · intro p hp
    have hx : (source v m).symm p ∈ closedBall (base m z) r :=
      hprod (show p ∈ B ×ˢ C from ⟨(hs' hp.1).2,(ht' hp.2).2⟩)
    change target v P (e ((source v m).symm p)) = _
    rw [he hx,forward_eq]
  · intro S
    change localFieldVectorHaar v n ((target v P ∘ (e ∘ (source v m).symm)) '' S) = _
    rw [Set.image_comp,Set.image_comp,target_mass,hm,hc',source_mass]

end SelmerRank.HigherWeilChartVolume
