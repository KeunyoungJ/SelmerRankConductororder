import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! An elementary disintegration for product coordinates with invariant
translations in the first coordinate. No local compactness is required. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace SelmerRank.WeilDisintegration

variable {T X Y : Type} [CommGroup T] [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure T) [SFinite μ] (ρ : Measure (T × X)) [SFinite ρ]

def fiber (B : Set T) : Measure X :=
  (μ B)⁻¹ • ((ρ.restrict {z | z.1⁻¹ ∈ B}).map Prod.snd)

instance fiber_sfinite (B : Set T) : SFinite (fiber μ ρ B) := by
  unfold fiber
  infer_instance

variable [MeasurableMul₂ T] [MeasurableInv T]

theorem exchange (hμ : ∀ a : T, MeasurePreserving (fun t => t*a) μ μ)
    (hρ : ∀ a : T, MeasurePreserving (fun z => (a*z.1,z.2)) ρ ρ) :
    MeasurePreserving (fun z : T × T × X => (z.2.1⁻¹,z.1,z.2.2)) (μ.prod ρ) (μ.prod ρ) := by
  have hd : MeasurePreserving (fun z : (T × X) × T => (z.1,z.2 * z.1.1⁻¹))
      (ρ.prod μ) (ρ.prod μ) :=
    (MeasurePreserving.id ρ).skew_product (g:=fun z t => t * z.1⁻¹)
      (measurable_snd.mul (measurable_fst.fst.inv))
      (Eventually.of_forall fun z => (hμ z.1⁻¹).map_eq)
  have hf : MeasurePreserving (fun z : T × T × X => (z.1 * z.2.1⁻¹,z.2))
      (μ.prod ρ) (μ.prod ρ) :=
    Measure.measurePreserving_swap.comp (hd.comp Measure.measurePreserving_swap)
  have hg : MeasurePreserving (fun z : T × T × X => (z.1,z.1*z.2.1,z.2.2))
      (μ.prod ρ) (μ.prod ρ) :=
    (MeasurePreserving.id μ).skew_product (g:=fun a (z : T × X) => (a*z.1,z.2))
      ((measurable_fst.mul measurable_snd.fst).prodMk measurable_snd.snd)
      (Eventually.of_forall fun a => (hρ a).map_eq)
  have h := hf.comp (hg.comp hf)
  have e (u v : T) : u * v⁻¹ * u⁻¹ = v⁻¹ := by rw [mul_right_comm,mul_inv_cancel,one_mul]
  simpa only [Function.comp_def,inv_mul_cancel_right,e] using h

omit [MeasurableMul₂ T] [MeasurableInv T] in
theorem cut (B : Set T)
    (E : Set (T × X)) (hE : MeasurableSet E) :
    μ.prod ((ρ.restrict {z | z.1⁻¹ ∈ B}).map Prod.snd) E =
      μ.prod ρ {z : T × T × X | z.2.1⁻¹ ∈ B ∧ (z.1,z.2.2) ∈ E} := by
  let D : Set (T × X) := {z | z.1⁻¹ ∈ B}
  let f : T × T × X → T × X := Prod.map id Prod.snd
  have hf : Measurable f := measurable_fst.prodMk measurable_snd.snd
  have he : μ.prod ((ρ.restrict D).map Prod.snd) =
      Measure.map f (μ.prod (ρ.restrict D)) := by
    have h := Measure.map_prod_map μ (ρ.restrict D) measurable_id measurable_snd
    rw [Measure.map_id] at h
    exact h
  change μ.prod ((ρ.restrict D).map Prod.snd) E = _
  rw [he,Measure.map_apply hf hE,← Measure.restrict_univ (μ:=μ),Measure.prod_restrict,
    Measure.restrict_apply (hf hE)]
  rw [Measure.restrict_univ]
  congr 1
  ext z
  exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,mem_univ _,h.1⟩⟩

theorem disintegrate (hμ : ∀ a : T, MeasurePreserving (fun t => t*a) μ μ)
    (hρ : ∀ a : T, MeasurePreserving (fun z => (a*z.1,z.2)) ρ ρ)
    (B : Set T) (hB : MeasurableSet B) (h₀ : μ B ≠ 0) (hfin : μ B ≠ ⊤) :
    μ.prod (fiber μ ρ B) = ρ := by
  ext E hE
  have h := (exchange μ ρ hμ hρ).measure_preimage (hB.prod hE).nullMeasurableSet
  rw [Measure.prod_prod] at h
  rw [fiber,Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul,
    cut μ ρ B E hE]
  exact (congrArg (fun r : ℝ≥0∞ => (μ B)⁻¹ * r) h).trans
    (by rw [← mul_assoc,ENNReal.inv_mul_cancel h₀ hfin,one_mul])

section Pair

variable (σ : Measure Y) [SFinite σ]

def arrange : (T × T) × X ≃ᵐ T × X × T :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl T) MeasurableEquiv.prodComm)

omit [CommGroup T] [MeasurableMul₂ T] [MeasurableInv T] in
theorem arrange_preserving (ν : Measure X) [SFinite ν] :
    MeasurePreserving arrange ((μ.prod μ).prod ν) (μ.prod (ν.prod μ)) :=
  ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc μ μ ν)

def quotient (e : T × X × T ≃ᵐ Y) (B : Set T) : Measure X :=
  fiber (μ.prod μ) (σ.map ((arrange.trans e).symm)) (B ×ˢ B)

instance quotient_sfinite (e : T × X × T ≃ᵐ Y) (B : Set T) :
    SFinite (quotient μ σ e B) := by
  unfold quotient
  infer_instance

omit [MeasurableInv T] [SFinite σ] in
theorem translated (e : T × X × T ≃ᵐ Y)
    (L : T → T → Y → Y) (hL : ∀ a b, MeasurePreserving (L a b) σ σ)
    (he : ∀ a b u z t, L a b (e (u,z,t)) = e (a*u,z,b*t))
    (r : T × T) :
    MeasurePreserving (fun q : (T × T) × X => (r*q.1,q.2))
      (σ.map (arrange.trans e).symm) (σ.map (arrange.trans e).symm) := by
  let f := arrange.trans e
  let g : (T × T) × X → (T × T) × X := fun q => (r*q.1,q.2)
  have hg : Measurable g :=
    ((measurable_const.mul measurable_fst.fst).prodMk
      (measurable_const.mul measurable_fst.snd)).prodMk measurable_snd
  have h : g ∘ f.symm = f.symm ∘ L r.1 r.2 := by
    funext y
    obtain ⟨⟨⟨u,t⟩,z⟩,rfl⟩ := f.surjective y
    rw [Function.comp_apply,Function.comp_apply,f.symm_apply_apply]
    exact (f.symm_apply_eq.mpr (he r.1 r.2 u z t)).symm
  refine ⟨hg,?_⟩
  change Measure.map g (σ.map f.symm) = _
  rw [Measure.map_map hg f.symm.measurable,h,← Measure.map_map f.symm.measurable
    (hL r.1 r.2).measurable,(hL r.1 r.2).map_eq]

theorem pair_preserving (hμ : ∀ a : T, MeasurePreserving (fun t => t*a) μ μ)
    (e : T × X × T ≃ᵐ Y) (L : T → T → Y → Y) (hL : ∀ a b, MeasurePreserving (L a b) σ σ)
    (he : ∀ a b u z t, L a b (e (u,z,t)) = e (a*u,z,b*t))
    (B : Set T) (hB : MeasurableSet B) (h₀ : μ B ≠ 0) (hfin : μ B ≠ ⊤) :
    MeasurePreserving e (μ.prod ((quotient μ σ e B).prod μ)) σ := by
  let : MeasurableMul₂ (T × T) :=
    ⟨(measurable_fst.fst.mul measurable_snd.fst).prodMk (measurable_fst.snd.mul measurable_snd.snd)⟩
  let : MeasurableInv (T × T) := ⟨measurable_fst.inv.prodMk measurable_snd.inv⟩
  have ht (a : T × T) : MeasurePreserving (fun t => t*a) (μ.prod μ) (μ.prod μ) :=
    (hμ a.1).prod (hμ a.2)
  let f := arrange.trans e
  have hm : (μ.prod μ).prod (quotient μ σ e B) = σ.map f.symm :=
    disintegrate (μ.prod μ) _ ht (translated σ e L hL he) _ (hB.prod hB)
      (by rw [Measure.prod_prod]; exact mul_ne_zero h₀ h₀)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hfin hfin)
  refine ⟨e.measurable,?_⟩
  rw [← (arrange_preserving μ (quotient μ σ e B)).map_eq,hm,
    Measure.map_map e.measurable arrange.measurable]
  change Measure.map f (σ.map f.symm) = σ
  rw [Measure.map_map f.measurable f.symm.measurable,f.self_comp_symm,Measure.map_id]

end Pair

end SelmerRank.WeilDisintegration
