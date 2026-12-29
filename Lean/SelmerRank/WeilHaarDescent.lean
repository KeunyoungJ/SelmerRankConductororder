import Mathlib.MeasureTheory.Group.Prod
import SelmerRank.WeilExtension

/-! Right translations and changes of scalar section descend through
adelic product coordinates. A finite positive fundamental mass also
gives invariance under inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3200
set_option Elab.async false
noncomputable section
open Filter Set MeasureTheory
open scoped Classical ENNReal

namespace SelmerRank.WeilHaarDescent

open WeilExtension (RightDomain)
section Coordinates
variable {T X Y : Type} [CommGroup T] [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableMul₂ T] [MeasurableInv T]
  {μ : Measure T} [SFinite μ] {ν ν' : Measure X} [SFinite ν] [SFinite ν']
  {σ : Measure Y} {B : Set T}

theorem descend
    (hμ : ∀ t : T, MeasurePreserving (fun u => u*t) μ μ)
    (hB : MeasurableSet B) (h₀ : μ B ≠ 0) (hfin : μ B ≠ ⊤)
    (e e' : T × X × T ≃ᵐ Y)
    (he : MeasurePreserving e (μ.prod (ν.prod μ)) σ)
    (he' : MeasurePreserving e' (μ.prod (ν'.prod μ)) σ)
    {R : Y → Y} (hR : MeasurePreserving R σ σ) (f : X → X)
    (h : ∀ x, ∃ t, ∀ a b, R (e (a,x,b)) = e' (a,f x,b*t)) :
    MeasurePreserving f ν ν' := by
  let l := e'.symm ∘ R ∘ e
  have hl : MeasurePreserving l (μ.prod (ν.prod μ)) (μ.prod (ν'.prod μ)) :=
    (he'.symm e').comp (hR.comp he)
  let c (x : X) := (l (1,x,1)).2.2
  have hc : Measurable c :=
    (hl.measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).snd.snd
  have h₁ : MeasurePreserving (fun p : X × T => (p.1,p.2 * (c p.1)⁻¹)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g:=fun x b => b*(c x)⁻¹)
      (measurable_snd.mul (hc.comp measurable_fst).inv)
      (Eventually.of_forall fun x => (hμ (c x)⁻¹).map_eq)
  have h₂ := hl.comp ((MeasurePreserving.id μ).prod h₁)
  have h₃ : MeasurePreserving (fun p : T × X × T => (p.1,f p.2.1,p.2.2))
      (μ.prod (ν.prod μ)) (μ.prod (ν'.prod μ)) := by
    convert h₂ using 1
    funext ⟨a,x,b⟩
    obtain ⟨t,ht⟩ := h x
    have hh (u v : T) : l (u,x,v) = (u,f x,v*t) := e'.symm_apply_eq.mpr (ht u v)
    have heq : c x = t := by unfold c; rw [hh,one_mul]
    change (a,f x,b) = l (a,x,b * (c x)⁻¹)
    rw [hh,heq,inv_mul_cancel_right]
  have hf : Measurable f :=
    (h₃.measurable.comp (measurable_const (a:=(1:T)) |>.prodMk
      (measurable_id.prodMk (measurable_const (a:=(1:T)))))).snd.fst
  refine ⟨hf,?_⟩
  ext E hE
  have h₄ := h₃.measure_preimage (hB.prod (hE.prod hB)).nullMeasurableSet
  change (μ.prod (ν.prod μ)) (B ×ˢ ((f ⁻¹' E) ×ˢ B)) =
    (μ.prod (ν'.prod μ)) (B ×ˢ (E ×ˢ B)) at h₄
  rw [Measure.map_apply hf hE]
  simp only [Measure.prod_prod, ENNReal.mul_right_inj h₀ hfin, ENNReal.mul_left_inj h₀ hfin] at h₄
  exact h₄

variable {N : Type} [Group N] [Group X] [Group Y]

theorem right
    (hμ : ∀ t : T, MeasurePreserving (fun u => u*t) μ μ)
    (hB : MeasurableSet B) (h₀ : μ B ≠ 0) (hfin : μ B ≠ ⊤)
    (e e' : T × X × T ≃ᵐ Y)
    (he : MeasurePreserving e (μ.prod (ν.prod μ)) σ)
    (he' : MeasurePreserving e' (μ.prod (ν'.prod μ)) σ)
    (p : N →* X) (i : T →* N) (j : N →* Y) (k : T → Y)
    (hex : p.ker = i.range) (hc : ∀ n t, i t*n = n*i t)
    (s s' : X → N) (hs : ∀ x, p (s x) = x) (hs' : ∀ x, p (s' x) = x)
    (h₁ : ∀ a x b, e (a,x,b) = k a * j (s x * i b))
    (h₂ : ∀ a x b, e' (a,x,b) = k a * j (s' x * i b))
    (n : N) (hr : MeasurePreserving (fun y => y * j n) σ σ) :
    MeasurePreserving (fun x => x * p n) ν ν' := by
  apply descend hμ hB h₀ hfin e e' he he' hr
  intro x
  have h : (s' (x*p n))⁻¹ * (s x * n) ∈ i.range := by
    rw [←hex,MonoidHom.mem_ker,map_mul,map_inv,map_mul,hs',hs,inv_mul_cancel]
  obtain ⟨t,ht⟩ := h
  have ht' : s' (x*p n) * i t = s x * n := by rw [ht,mul_inv_cancel_left]
  refine ⟨t,fun a b => ?_⟩
  rw [h₁,h₂,mul_assoc,←map_mul,mul_assoc,hc,←mul_assoc,←ht',mul_assoc,←map_mul,mul_comm t b]

end Coordinates

section Inversion
variable {G X : Type} [Group G] [Group X] [MeasurableSpace X] [MeasurableMul₂ X] [MeasurableInv X]
  {μ : Measure X} [SFinite μ] {δ : G →* X} {D : Set X}

theorem inversion
    (hr : ∀ a : X, MeasurePreserving (fun x => x*a) μ μ)
    (hD : MeasurableSet D) (hd : RightDomain δ D)
    (h₀ : μ D ≠ 0) (hfin : μ D ≠ ⊤)
    (hu : ∀ E : Set X, MeasurableSet E → RightDomain δ E → μ E = μ D) :
    MeasurePreserving (fun x : X => x⁻¹) μ μ := by
  let : μ.IsMulRightInvariant := ⟨fun g => (hr g).map_eq⟩
  have hh (x : X) : μ ((fun y => x*y) ⁻¹' D) = μ D := by
    apply hu _ (hD.preimage (measurable_const_mul _))
    intro y
    simpa only [mem_preimage,mul_assoc] using hd (x*y)
  have hp := measurePreserving_mul_prod_inv_right μ μ
  refine ⟨measurable_inv,?_⟩
  ext E hE
  rw [Measure.map_apply measurable_inv hE]
  apply (ENNReal.mul_right_inj h₀ hfin).mp
  have hei := hE.preimage measurable_inv
  have hi := hp.measure_preimage (hD.prod hE).nullMeasurableSet
  rw [Measure.prod_prod,Measure.prod_apply (hp.measurable (hD.prod hE))] at hi
  rw [←hi,←setLIntegral_const,←lintegral_indicator hei]
  apply lintegral_congr
  intro x
  by_cases hx : x⁻¹ ∈ E
  · rw [indicator_of_mem (show x ∈ (fun x : X => x⁻¹) ⁻¹' E from hx)]
    simpa only [preimage,mem_prod,mem_ofPred_eq,hx,and_true] using (hh x).symm
  · rw [indicator_of_notMem (show x ∉ (fun x : X => x⁻¹) ⁻¹' E from hx)]
    simp [preimage,hx]

omit [SFinite μ] [MeasurableMul₂ X] [MeasurableInv X] in
theorem left (hi : MeasurePreserving (fun x : X => x⁻¹) μ μ)
    (hr : ∀ a : X, MeasurePreserving (fun x => x*a) μ μ) (a : X) :
    MeasurePreserving (fun x => a*x) μ μ := by
  simpa only [Function.comp_def,mul_inv_rev,inv_inv] using hi.comp ((hr a⁻¹).comp hi)

end Inversion

end SelmerRank.WeilHaarDescent
