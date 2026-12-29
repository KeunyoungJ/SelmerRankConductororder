import SelmerRank.HigherWindowCompare

/-! Compact archimedean vectors give a closed membership condition for
each rational vector. The resulting counting functions are measurable. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option Elab.async false
noncomputable section
open NumberField Matrix Set MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel QuarticArchChart.completionProper
  QuarticArchChart.completionCharZero

variable {K : Type} [Field K] [NumberField K] {d r : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]

omit [NumberField K] in
theorem vectors_compact (R : ℝ) :
    IsCompact {f : Vectors K d | ∀ v i, ‖f v i‖ ≤ R} := by
  have he : {f : Vectors K d | ∀ v i, ‖f v i‖ ≤ R} =
      Set.pi Set.univ (fun v : InfinitePlace K => Set.pi Set.univ (fun _ : Fin d =>
        Metric.closedBall (0 : v.Completion) R)) := by
    ext f
    simp [Set.mem_pi,Metric.mem_closedBall,dist_zero_right]
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))

variable (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hc : ∀ v, Continuous (L v))

include hc

omit [NumberField K] [∀ v, Group (G v)] in
theorem action_joint {X : Type} [TopologicalSpace X] (g : X → Arch G) (f : X → Vectors K d)
    (hg : Continuous g) (hf : Continuous f) : Continuous (fun z => action L (g z) (f z)) := by
  apply continuous_pi
  intro v
  apply continuous_pi
  intro i
  simp only [action,Matrix.mulVec,dotProduct]
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp ((continuous_apply i).comp
    ((hc v).comp ((continuous_apply v).comp hg)))).mul
      ((continuous_apply j).comp ((continuous_apply v).comp hf))

omit [∀ v, Group (G v)] in
theorem translate_closed (W : Set (Arch G)) (hw : IsCompact W) (H t : ℝ) (x : Fin d → K) :
    IsClosed {g : Arch G | Translate L W H t g x} := by
  let U := W ×ˢ {f : Vectors K d | ∀ v i, ‖f v i‖ ≤ H * height K t}
  let : CompactSpace U := isCompact_iff_compactSpace.mp (hw.prod (vectors_compact _))
  let A : Arch G × U → Vectors K d := fun z => action L z.1 (action L z.2.val.1 z.2.val.2)
  have hA : Continuous A := action_joint L hc _ _ continuous_fst
    (action_joint L hc _ _ (continuous_subtype_val.comp continuous_snd).fst
      (continuous_subtype_val.comp continuous_snd).snd)
  let S := {z : Arch G × U | embed x = A z}
  have hS : IsClosed S := isClosed_eq continuous_const hA
  have he : {g : Arch G | Translate L W H t g x} = Prod.fst '' S := by
    ext g
    constructor
    · rintro ⟨w,hw',f,hf,e⟩
      exact ⟨(g,⟨(w,f),hw',hf⟩),e,rfl⟩
    · rintro ⟨⟨g,⟨⟨w,f⟩,hw',hf⟩⟩,e,rfl⟩
      exact ⟨w,hw',f,hf,e⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hS

omit [∀ v, Group (G v)] in
theorem window_closed (D : CuspData) (W : Set (Arch G)) (hw : IsCompact W)
    (H t : ℝ) (x : Fin d → K) : IsClosed {g : Arch G | Window L D W H t g x} := by
  let P := Good D x ∧ ∀ i, x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K)
  have he : {g : Arch G | Window L D W H t g x} = {g | P} ∩ {g | Translate L W H t g x} := by
    ext g
    exact and_assoc.symm
  rw [he]
  exact (isClosed_const).inter (translate_closed L hc W hw H t x)

section Measurable
variable [MeasurableSpace (Arch G)] [BorelSpace (Arch G)]

omit [∀ v, Group (G v)] in
theorem tally_measurable (P : (Fin d → K) → Prop) (W : Set (Arch G)) (hw : IsCompact W)
    (H t : ℝ) : Measurable (tally L P W H t) := by
  unfold tally
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  apply Measurable.tsum
  intro x
  have hs : MeasurableSet {g | P x ∧ Translate L W H t g x} :=
    ((isClosed_const).inter (translate_closed L hc W hw H t x)).measurableSet
  exact Measurable.ite hs measurable_const measurable_const

omit [∀ v, Group (G v)] in
theorem count_measurable (D : CuspData) (W : Set (Arch G)) (hw : IsCompact W)
    (H t : ℝ) : Measurable (count L D W H t) := by
  unfold count
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  apply Measurable.tsum
  intro x
  exact Measurable.ite (window_closed L hc D W hw H t x).measurableSet
    measurable_const measurable_const

end Measurable

variable [∀ v, IsTopologicalGroup (G v)]

omit [∀ v, IsTopologicalGroup (G v)] [∀ v, Group (G v)] in
theorem count_finite (D : CuspData) (W : Set (Arch G)) (hw : IsCompact W)
    (H t : ℝ) (g : Arch G) : count L D W H t g ≠ ⊤ := by
  obtain ⟨C,_,hC⟩ := compact_bound L hc W hw
  obtain ⟨A,_,hA⟩ := compact_bound L hc {g} isCompact_singleton
  let R := fun _ : Fin d => max 0 (A * (C * (H * height K t)))
  have hR (i) : 0 ≤ R i := le_max_left _ _
  refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (count_bound D R hR _ ?_)
  intro x hx
  obtain ⟨hx,hi,w,hw',f,hf,he⟩ := hx
  refine ⟨hx,fun i => ⟨hi i,norm_mixed _ _ (fun v => ?_)⟩⟩
  change ‖embed x v i‖ ≤ _
  rw [he]
  exact (hA g (mem_singleton g) _ _ (hC w hw' f _ hf) v i).trans (le_max_right _ _)

omit hc [NumberField K] in
theorem band_compact {T : (Fin r → ℕ) → Arch G} (B : BandData (Arch G) T)
    (b : Fin r → ℕ) : IsCompact (band B b) :=
  (B.compact.mul isCompact_singleton).mul B.compactC

omit hc in
theorem deep_measurable [∀ v, T2Space (G v)] [MeasurableSpace (Arch G)] [BorelSpace (Arch G)]
    {T : (Fin r → ℕ) → Arch G} (B : BandData (Arch G) T) (s : ℕ) (t ε : ℝ) :
    MeasurableSet (deep B s t ε) :=
  MeasurableSet.iUnion (fun b => (band_compact B b.val).measurableSet)

omit hc in
theorem measurable_tallyFour (P : (Fin 20 → K) → Prop)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (H t : ℝ) :
    Measurable (tally actFour P W H t) :=
  tally_measurable actFour (fun _ => four_matrix) P W hw H t

omit hc in
theorem measurable_tallyFive (P : (Fin 50 → K) → Prop)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (H t : ℝ) :
    Measurable (tally actFive P W H t) :=
  tally_measurable actFive (fun _ => five_matrix) P W hw H t

end SelmerRank.HigherSiegel
