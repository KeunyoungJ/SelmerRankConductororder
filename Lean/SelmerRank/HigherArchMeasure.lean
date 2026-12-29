import SelmerRank.HigherArchInverse
import SelmerRank.HigherWeilOrdinary
import SelmerRank.PfaffianWeilTorusDomain

/-! Recover the archimedean factors by restricting the adelic chart
to the finite integral subgroups and projecting to infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open MeasureTheory Set NumberField
open scoped Classical ENNReal NumberField
namespace SelmerRank.HigherSiegel

theorem restrict_chart {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure X} {ν : Measure Y}
    {σ : Measure A} {τ : Measure B} {f : X → Y} {p : X → A} {q : Y → B} {g : A → B}
    (hf : MeasurePreserving f μ ν) {D : Set Y} (hD : MeasurableSet D)
    (hp : MeasurePreserving p (μ.restrict (f ⁻¹' D)) σ)
    (hq : MeasurePreserving q (ν.restrict D) τ) (hm : Measurable g)
    (he : g ∘ p = q ∘ f) : MeasurePreserving g σ τ := by
  refine ⟨hm,?_⟩
  rw [←hp.map_eq,Measure.map_map hm hp.measurable,he,
    ←Measure.map_map hq.measurable hf.measurable,←Measure.restrict_map hf.measurable hD,
    hf.map_eq,hq.map_eq]

theorem finite_slice {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {U : Set Y} (hU : ν U = 1) :
    MeasurePreserving Prod.fst ((μ.prod ν).restrict (Prod.snd ⁻¹' U)) μ := by
  refine ⟨measurable_fst,?_⟩
  ext T hT
  rw [Measure.map_apply measurable_fst hT,Measure.restrict_apply (measurable_fst hT)]
  change (μ.prod ν) (T ×ˢ U) = μ T
  rw [Measure.prod_prod,hU,mul_one]

theorem restrict_pair {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {σ : Measure A} {τ : Measure B} [SFinite τ] {p : X → A} {q : Y → B}
    {D : Set X} {E : Set Y} (hp : MeasurePreserving p (μ.restrict D) σ)
    (hq : MeasurePreserving q (ν.restrict E) τ) :
    MeasurePreserving (Prod.map p q) ((μ.prod ν).restrict (D ×ˢ E)) (σ.prod τ) := by
  rw [←Measure.prod_restrict]
  exact hp.prod hq


theorem arch_product {T G A B T' G' A' B' : Type} [MeasurableSpace T] [MeasurableSpace G]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T'] [MeasurableSpace G']
    [MeasurableSpace A'] [MeasurableSpace B']
    {μ : Measure T} [SFinite μ] {ν : Measure G} [SFinite ν]
    {ρ : Measure A} [SFinite ρ] {τ : Measure B} [SFinite τ]
    {μ' : Measure T'} [SFinite μ'] {ν' : Measure G'} [SFinite ν']
    {ρ' : Measure A'} {τ' : Measure B'} [SFinite τ']
    {U : Set T} {V : Set G} {D : Set A} {E : Set B}
    {p : T → T'} {q : G → G'} {r : A → A'} {s : B → B'}
    (hp : MeasurePreserving p (μ.restrict U) μ') (hq : MeasurePreserving q (ν.restrict V) ν')
    (hr : MeasurePreserving r (ρ.restrict D) ρ') (hs : MeasurePreserving s (τ.restrict E) τ')
    (hD : MeasurableSet D) (hE : MeasurableSet E)
    (f : T × G × T → A × B) (g : T' × G' × T' → A' × B')
    (hf : MeasurePreserving f (μ.prod (ν.prod μ)) (ρ.prod τ))
    (hd : f ⁻¹' (D ×ˢ E) = U ×ˢ (V ×ˢ U)) (hg : Measurable g)
    (he : g ∘ Prod.map p (Prod.map q p) = Prod.map r s ∘ f) :
    MeasurePreserving g (μ'.prod (ν'.prod μ')) (ρ'.prod τ') := by
  apply restrict_chart hf (hD.prod hE) _ (restrict_pair hr hs) hg he
  rw [hd]
  exact restrict_pair hp (restrict_pair hq hp)

end SelmerRank.HigherSiegel
