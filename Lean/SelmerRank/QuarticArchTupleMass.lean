import SelmerRank.QuarticArchPlaceMass

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.QuarticArchChart
/- Multiply the one-place formulas before introducing any Borel cut in the invariant tuple. -/
section


theorem factor_ne_top {F : Type} [NontriviallyNormedField F] [MeasurableSpace F]
    [BorelSpace F] [ProperSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] (d : ℕ) :
    factor μ d≠⊤ := by
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  let W := quarticArchStandardWindow F
  let J (x : Fin 3→F) := ‖den x‖⁻¹^(2*d)
  have hW : IsCompact W := quarticArchStandardWindow_compact
  have hc : ContinuousOn J W := by
    have h : Continuous (den (F:=F)) := by unfold den;fun_prop
    exact (h.norm.continuousOn.inv₀ (fun x hx=>norm_ne_zero_iff.mpr
      (quarticArchStandardWindow_den x hx))).pow _
  have hi : IntegrableOn J W (vector μ 3) := hc.integrableOn_compact hW
  rw [weight,withDensity_apply _ hW.isClosed.measurableSet]
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by change 0≤‖den x‖⁻¹^(2*d);positivity))).mpr hi

theorem sigmaFinite_smul {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {C : ℝ≥0∞} (hc : C≠⊤) : SigmaFinite (C • μ) := by
  rw [←withDensity_const]
  exact SigmaFinite.withDensity_of_ne_top' (fun _=>hc)

theorem pi_map_scaled {ι : Type} [Fintype ι] {X Y : ι→Type}
    [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)]
    (μ : ∀ i,Measure (X i)) (ν : ∀ i,Measure (Y i)) [∀ i,SigmaFinite (ν i)]
    (f : ∀ i,X i→Y i) (hf : ∀ i,Measurable (f i)) (C : ι→ℝ≥0∞)
    (hc : ∀ i,C i≠⊤) (h : ∀ i,Measure.map (f i) (μ i)=C i • ν i) :
    Measure.map (fun x i=>f i (x i)) (Measure.pi μ)=(∏ i,C i) • Measure.pi ν := by
  let (i : ι) : SigmaFinite ((μ i).map (f i)) := by
    rw [h]
    exact sigmaFinite_smul _ (hc i)
  rw [Measure.pi_map_pi (μ:=μ) (f:=f) (fun i=>(hf i).aemeasurable)]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [h,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper
variable {K : Type} [Field K] [NumberField K]

abbrev ArchMatrix (K : Type) [Field K] := ∀ v : InfinitePlace K,Matrix (Fin 2) (Fin 2) v.Completion
abbrev ArchVector (K : Type) [Field K] (n : ℕ) := ∀ v : InfinitePlace K, Fin n→v.Completion

def archVectorHaar (μ : ∀ v : InfinitePlace K,Measure v.Completion) (n : ℕ) : Measure (ArchVector K n) :=
  Measure.pi (fun v=>vector (μ v) n)

def tuplePair (x : ArchVector K 5) : ArchVector K 2 := fun v=>pair (x v)

def tupleBase (σ : ArchSectionLabels K) : Set (ArchVector K 2) :=
  Set.pi Set.univ (fun v=>placeBase v (σ v))

def tupleWindow (σ b : ArchSectionLabels K) (t : ℝ) (H : ArchMatrix K) : Set (ArchVector K 5) :=
  Set.pi Set.univ (fun v=>placeWindow v (σ v) (b v) t (H v))

def archFactor (μ : ∀ v : InfinitePlace K,Measure v.Completion) :=
  ∏ v,factor (μ v) v.mult

omit [NumberField K] in
theorem tuplePair_measurable : Measurable (tuplePair (K:=K)) :=
  Measurable.of_eval (fun v=>pair_continuous.measurable.comp (measurable_pi_apply v))

theorem tupleBase_measurable (σ : ArchSectionLabels K) : MeasurableSet (tupleBase σ) :=
  MeasurableSet.univ_pi (fun v=>placeBase_measurable v (σ v))

variable (μ : ∀ v : InfinitePlace K,Measure v.Completion) [∀ v,(μ v).IsAddHaarMeasure]

theorem tuple_map (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (t : ℝ) (ht : 0<t) (H : ArchMatrix K) (hH : ∀ v,(H v).det≠0) :
    MeasurableSet (tupleWindow σ (fun v=>(b v).val) t H) ∧
    Measure.map tuplePair ((archVectorHaar μ 5).restrict (tupleWindow σ (fun v=>(b v).val) t H))=
      archFactor μ • (archVectorHaar μ 2).restrict (tupleBase σ) := by
  have h (v : InfinitePlace K) := place_map v (μ v) (σ v) (b v).val (b v).property t ht (H v) (hH v)
  refine ⟨MeasurableSet.univ_pi fun v=>(h v).1,?_⟩
  rw [archVectorHaar,archVectorHaar,tupleWindow,tupleBase,Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  exact pi_map_scaled _ _ (fun _=>pair) (fun _=>pair_continuous.measurable)
    (fun v=>factor (μ v) v.mult) (fun v=>factor_ne_top (μ v) v.mult) (fun v=>(h v).2)

theorem tuple_map_cut (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (t : ℝ) (ht : 0<t) (H : ArchMatrix K) (hH : ∀ v,(H v).det≠0)
    {D : Set (ArchVector K 2)} (hD : MeasurableSet D) :
    Measure.map tuplePair ((archVectorHaar μ 5).restrict
      (tuplePair ⁻¹' D ∩ tupleWindow σ (fun v=>(b v).val) t H))=
      archFactor μ • (archVectorHaar μ 2).restrict (D ∩ tupleBase σ) := by
  rw [←Measure.restrict_restrict (hD.preimage tuplePair_measurable),
    ←Measure.restrict_map tuplePair_measurable hD,(tuple_map μ σ b t ht H hH).2,
    Measure.restrict_smul,Measure.restrict_restrict hD]

end

end SelmerRank.QuarticArchChart
