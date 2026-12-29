import SelmerRank.HigherWeilFiberVolume

/-! The fiber of the group-section map is the full stabilizer when
the parameter is determined by the image. Fubini on the domain gives
the arrival measure at each parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilOrbitVolume
open HigherWeilPatchVolume HigherWeilFiberVolume

section Fibers

variable {G X Z : Type}

def domain (f : G × Z → X) (T : Set Z) (P : X → Prop) :=
  {p | p.2 ∈ T ∧ P (f p)}

def Separate (f : G × Z → X) (T : Set Z) : Prop :=
  ∀ p q, p.2 ∈ T → q.2 ∈ T → f p = f q → p.2 = q.2

theorem separate_of_recover {f : G × Z → X} {T : Set Z} (a : X → Z)
    (ha : ∀ p, p.2 ∈ T → a (f p) = p.2) : Separate f T := by
  intro p q hp hq he
  rw [←ha p hp,he,ha q hq]

theorem count_stabilizer [Group G] [MulAction G X] (σ : Z → X) (f : G × Z → X)
    (hf : ∀ p, f p = p.1⁻¹ • σ p.2) (T : Set Z) (P : X → Prop)
    (hs : Separate f T) (p : G × Z) (hp : p ∈ domain f T P) :
    count f (domain f T P) (f p) = (ENat.card (MulAction.stabilizer G (σ p.2)) : ℝ≥0∞) := by
  let S := {q ∈ domain f T P | f q = f p}
  let H := MulAction.stabilizer G (σ p.2)
  have he (a : H) : f (a.val * p.1,p.2) = f p := by
    rw [hf,hf p]
    change (a.val * p.1)⁻¹ • σ p.2 = _
    rw [mul_inv_rev,mul_smul,show a.val⁻¹ • σ p.2 = σ p.2 from H.inv_mem a.property]
  let k : H → S := fun a => ⟨(a.val * p.1,p.2),⟨hp.1,(he a).symm ▸ hp.2⟩,he a⟩
  have hk : Function.Bijective k := by
    constructor
    · intro a b h
      exact Subtype.ext (mul_right_cancel (show a.val * p.1 = b.val * p.1 from
        congrArg (fun z => z.val.1) h))
    · intro q
      have hz := hs q.val p q.property.1.1 hp.1 q.property.2
      have hh : q.val.1 * p.1⁻¹ ∈ H := by
        change (q.val.1 * p.1⁻¹) • σ p.2 = σ p.2
        rw [mul_smul,←hf p,←q.property.2,hf,smul_inv_smul,hz]
      exact ⟨⟨_,hh⟩,Subtype.ext (Prod.ext (inv_mul_cancel_right _ _) hz.symm)⟩
  change (ENat.card S : ℝ≥0∞) = _
  rw [←ENat.card_congr (Equiv.ofBijective k hk)]

end Fibers

section Measures
variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K} {n : ℕ}
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {μ : Measure G} [SFinite μ]
    {f : G × (Fin 2 → LocalField v) → Fin n → LocalField v} {c : LocalField v}
    {T : Set (Fin 2 → LocalField v)} {P : (Fin n → LocalField v) → Prop}

omit [SFinite μ] [SecondCountableTopology G] in
theorem domain_measurable (hT : MeasurableSet T) (hP : MeasurableSet {x | P x})
    (h : ∀ p : G × (Fin 2 → LocalField v), p.2 ∈ T → Around v μ f c p.1 p.2) :
    MeasurableSet (domain f T P) := by
  have hc : ContinuousOn f (Prod.snd ⁻¹' T) := by
    intro p hp
    obtain ⟨B,C,hB,_,hx,hC,_,hy,H⟩ := h p hp
    exact (H.cont.continuousAt ((hB.prod hC).mem_nhds
      (show p ∈ B ×ˢ C from ⟨hx,hy⟩))).continuousWithinAt
  let D : Set (G × (Fin 2 → LocalField v)) := Prod.snd ⁻¹' T
  have hd : MeasurableSet D := hT.preimage measurable_snd
  have hm := (MeasurableEmbedding.subtype_coe hd).measurableSet_image'
    (hP.preimage (continuousOn_iff_continuous_domRestrict.mp hc).measurable)
  change MeasurableSet ((Subtype.val : D → _) '' (Subtype.val ⁻¹' (f ⁻¹' {x | P x}))) at hm
  rw [Set.image_preimage_eq_inter_range,Subtype.range_val,Set.inter_comm] at hm
  exact hm

theorem area (hT : MeasurableSet T) (hP : MeasurableSet {x | P x})
    (h : ∀ p : G × (Fin 2 → LocalField v), p.2 ∈ T → Around v μ f c p.1 p.2) :
    MeasurableSet (f '' domain f T P) ∧
    (∫⁻ y, count f (domain f T P) y ∂localFieldVectorHaar v n) =
      ENNReal.ofReal ‖c‖ * ∫⁻ z in T, μ {g | P (f (g,z))} ∂localFieldVectorHaar v 2 := by
  have hm := domain_measurable hT hP h
  obtain ⟨_,hs,he⟩ := HigherWeilFiberVolume.area hm (fun p hp => h p hp.1)
  refine ⟨hs,?_⟩
  rw [he,Measure.prod_apply_symm hm,←lintegral_indicator hT]
  congr 1
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]
    simp [domain,hz]
  · rw [Set.indicator_of_notMem hz]
    simp [domain,hz]

theorem stabilizer_area [Group G] [MulAction G (Fin n → LocalField v)]
    (σ : (Fin 2 → LocalField v) → Fin n → LocalField v)
    (hf : ∀ p, f p = p.1⁻¹ • σ p.2) (hs : Separate f T)
    (hT : MeasurableSet T) (hP : MeasurableSet {x | P x})
    (h : ∀ p : G × (Fin 2 → LocalField v), p.2 ∈ T → Around v μ f c p.1 p.2) :
    MeasurableSet (f '' domain f T P) ∧
    (∫⁻ y in f '' domain f T P, (ENat.card (MulAction.stabilizer G y) : ℝ≥0∞)
        ∂localFieldVectorHaar v n) =
      ENNReal.ofReal ‖c‖ * ∫⁻ z in T, μ {g | P (f (g,z))} ∂localFieldVectorHaar v 2 := by
  obtain ⟨hm,he⟩ := area hT hP h
  refine ⟨hm,?_⟩
  rw [← he,←lintegral_indicator hm]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ f '' domain f T P
  · rw [Set.indicator_of_mem hy]
    obtain ⟨p,hp,rfl⟩ := hy
    rw [count_stabilizer σ f hf T P hs p hp]
    have e := MulAction.stabilizerEquivStabilizer (hf p)
    exact congrArg ENat.toENNReal (ENat.card_congr e.symm.toEquiv)
  · have he' : {x ∈ domain f T P | f x = y} = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => hy ⟨x,hx.1,hx.2⟩)
    rw [Set.indicator_of_notMem hy,HigherWeilFiberVolume.count,he']
    simp

end Measures
end SelmerRank.HigherWeilOrbitVolume
