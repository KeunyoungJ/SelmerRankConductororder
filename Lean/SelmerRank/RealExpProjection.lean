import SelmerRank.RealExpFamily
import Mathlib.Topology.Separation.GDelta

/-! Quantifier-free RealExpRegion and one finite-dimensional projection are Borel.
The proof uses σ-compact graphs and does not assume quantifier elimination. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Set TopologicalSpace
open scoped Classical

namespace SelmerRank.RealExpRegion

section Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem sigmaClosed [SigmaCompactSpace X] {s : Set X} (h : IsClosed s) :
    IsSigmaCompact s :=
  isSigmaCompact_univ.of_isClosed_subset h (subset_univ _)

theorem sigmaOpen [SigmaCompactSpace X] [PerfectlyNormalSpace X] {s : Set X} (h : IsOpen s) :
    IsSigmaCompact s := by
  obtain ⟨U,ho,he⟩ := h.isClosed_compl.isGδ.eq_iInter_nat
  rw [← compl_compl s,he,compl_iInter]
  exact isSigmaCompact_iUnion _ fun n => sigmaClosed (ho n).isClosed_compl

theorem sigmaPreimage [SigmaCompactSpace X] [T2Space Y]
    {f : X → Y} {s : Set Y} (hf : Continuous f) (hs : IsSigmaCompact s) :
    IsSigmaCompact (f ⁻¹' s) := by
  obtain ⟨K,hK,rfl⟩ := hs
  rw [preimage_iUnion]
  exact isSigmaCompact_iUnion _ fun n => sigmaClosed ((hK n).isClosed.preimage hf)

theorem sigmaInter [T2Space X] {s t : Set X} (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) :
    IsSigmaCompact (s ∩ t) := by
  obtain ⟨K,hK,rfl⟩ := ht
  rw [inter_iUnion]
  apply isSigmaCompact_iUnion
  intro n
  obtain ⟨L,hL,rfl⟩ := hs
  rw [iUnion_inter]
  exact isSigmaCompact_iUnion_of_isCompact _ fun m => (hL m).inter_right (hK n).isClosed

theorem sigmaUnion {s t : Set X} (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) :
    IsSigmaCompact (s ∪ t) := by
  rw [union_eq_iUnion]
  exact isSigmaCompact_iUnion _ (by rintro (_|_) <;> assumption)

theorem sigmaMeasurable [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {s : Set X} (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K,hK,rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

variable [T2Space X] [SigmaCompactSpace X]

def SigmaGraph (f : X → ℝ) : Prop := IsSigmaCompact {z : X × ℝ | z.2 = f z.1}

omit [T2Space X] in
theorem sigmaContinuous {f : X → ℝ} (hf : Continuous f) : SigmaGraph f :=
  sigmaClosed (isClosed_eq continuous_snd (hf.comp continuous_fst))

theorem sigmaPair {f g : X → ℝ} (hf : SigmaGraph f) (hg : SigmaGraph g) :
    IsSigmaCompact {z : X × ℝ × ℝ | z.2.1 = f z.1 ∧ z.2.2 = g z.1} :=
  sigmaInter (sigmaPreimage (f := fun z : X × ℝ × ℝ => (z.1,z.2.1)) (by fun_prop) hf)
    (sigmaPreimage (f := fun z : X × ℝ × ℝ => (z.1,z.2.2)) (by fun_prop) hg)

theorem sigmaPairImage {f g : X → ℝ} (hf : SigmaGraph f) (hg : SigmaGraph g)
    (u : ℝ × ℝ → ℝ) (hu : Continuous u) : SigmaGraph (fun x => u (f x,g x)) := by
  have he : {z : X × ℝ | z.2 = u (f z.1,g z.1)} =
      (fun z : X × ℝ × ℝ => (z.1,u z.2)) ''
        {z : X × ℝ × ℝ | z.2.1 = f z.1 ∧ z.2.2 = g z.1} := by
    ext ⟨x,y⟩
    constructor
    · rintro (h : y = u (f x,g x))
      exact ⟨(x,f x,g x),⟨rfl,rfl⟩,by rw [h]⟩
    · rintro ⟨⟨z,a,b⟩,⟨ha,hb⟩,he⟩
      cases he
      exact congrArg u (Prod.ext ha hb)
  unfold SigmaGraph
  rw [he]
  exact (sigmaPair hf hg).image (by fun_prop)

theorem sigmaUnary {f : X → ℝ} (hf : SigmaGraph f) (u : ℝ → ℝ)
    (hu : ContinuousOn u {0}ᶜ) : SigmaGraph (fun x => u (f x)) := by
  let S := {z : X × ℝ | z.2 = f z.1}
  let Z := {z : X × ℝ | z.2 = 0}
  let m := fun z : X × ℝ => (z.1,u z.2)
  have e : {z : X × ℝ | z.2 = u (f z.1)} = m '' (S ∩ Z) ∪ m '' (S ∩ Zᶜ) := by
    rw [←image_union,←inter_union_distrib_left,union_compl_self,inter_univ]
    ext ⟨x,y⟩
    constructor
    · rintro (h : y = u (f x))
      exact ⟨(x,f x),rfl,by rw [h]⟩
    · rintro ⟨⟨z,a⟩,ha,he⟩
      cases he
      exact congrArg u ha
  have hz : IsSigmaCompact Z := sigmaClosed (isClosed_eq continuous_snd continuous_const)
  have hn : IsSigmaCompact Zᶜ :=
    sigmaPreimage (f := Prod.snd) continuous_snd (sigmaOpen (isOpen_compl_singleton (x := (0:ℝ))))
  unfold SigmaGraph
  rw [e]
  apply sigmaUnion
  · apply (sigmaInter hf hz).image_of_continuousOn
    exact (show Continuous (fun z : X × ℝ => (z.1,u 0)) by fun_prop).continuousOn.congr
      fun z h => Prod.ext rfl (congrArg u h.2)
  · apply (sigmaInter hf hn).image_of_continuousOn
    exact continuousOn_fst.prodMk (hu.comp continuousOn_snd (fun _ h => h.2))

theorem sigmaRelation {f g : X → ℝ} (hf : SigmaGraph f) (hg : SigmaGraph g)
    (R : ℝ → ℝ → Prop) (hR : IsSigmaCompact {p : ℝ × ℝ | R p.1 p.2}) :
    IsSigmaCompact {x : X | R (f x) (g x)} := by
  have he : {x : X | R (f x) (g x)} = Prod.fst ''
      ({z : X × ℝ × ℝ | z.2.1 = f z.1 ∧ z.2.2 = g z.1} ∩
        Prod.snd ⁻¹' {p : ℝ × ℝ | R p.1 p.2}) := by
    ext x
    constructor
    · exact fun h => ⟨(x,f x,g x),⟨⟨rfl,rfl⟩,h⟩,rfl⟩
    · rintro ⟨⟨y,a,b⟩,⟨⟨ha,hb⟩,hr⟩,rfl⟩
      change a = f y at ha
      change b = g y at hb
      subst a b
      exact hr
  rw [he]
  exact (sigmaInter (sigmaPair hf hg) (sigmaPreimage continuous_snd hR)).image continuous_fst

end Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem scalarGraph {f : E → ℝ} (hf : RealExpScalar E f) : SigmaGraph f := by
  induction hf with
  | const _ => exact sigmaContinuous continuous_const
  | linear l => exact sigmaContinuous l.continuous_of_finiteDimensional
  | add _ _ hf hg => exact sigmaPairImage hf hg (fun z => z.1+z.2) (by fun_prop)
  | mul _ _ hf hg => exact sigmaPairImage hf hg (fun z => z.1*z.2) (by fun_prop)
  | neg _ hf => exact sigmaUnary hf (fun z => -z) continuous_neg.continuousOn
  | inv _ hf => exact sigmaUnary hf Inv.inv continuousOn_inv₀
  | abs _ hf => exact sigmaUnary hf abs continuous_abs.continuousOn
  | max _ _ hf hg => exact sigmaPairImage hf hg (fun z => max z.1 z.2) (by fun_prop)
  | sqrt _ hf => exact sigmaUnary hf Real.sqrt Real.continuous_sqrt.continuousOn
  | log _ hf => exact sigmaUnary hf Real.log Real.continuousOn_log

theorem sigmaCompact_pair {p : E → Prop} (hp : RealExpRegion E p) :
    IsSigmaCompact {x | p x} ∧ IsSigmaCompact {x | ¬p x} := by
  induction hp with
  | truth => simpa using And.intro (isSigmaCompact_univ (X:=E)) (isSigmaCompact_empty (X:=E))
  | lt hf hg =>
    simp only [not_lt]
    exact ⟨sigmaRelation (scalarGraph hf) (scalarGraph hg) (· < ·)
      (sigmaOpen (isOpen_lt continuous_fst continuous_snd)),
      sigmaRelation (scalarGraph hg) (scalarGraph hf) (· ≤ ·)
        (sigmaClosed (isClosed_le continuous_fst continuous_snd))⟩
  | le hf hg =>
    simp only [not_le]
    exact ⟨sigmaRelation (scalarGraph hf) (scalarGraph hg) (· ≤ ·)
      (sigmaClosed (isClosed_le continuous_fst continuous_snd)),
      sigmaRelation (scalarGraph hg) (scalarGraph hf) (· < ·)
        (sigmaOpen (isOpen_lt continuous_fst continuous_snd))⟩
  | eq hf hg =>
    exact ⟨sigmaRelation (scalarGraph hf) (scalarGraph hg) (· = ·)
      (sigmaClosed (isClosed_eq continuous_fst continuous_snd)),
      sigmaRelation (scalarGraph hf) (scalarGraph hg) (· ≠ ·)
        (sigmaOpen (isClosed_eq continuous_fst continuous_snd).isOpen_compl)⟩
  | and _ _ hp hq =>
    simp only [not_and_or]
    exact ⟨sigmaInter hp.1 hq.1,sigmaUnion hp.2 hq.2⟩
  | not _ hp => simpa only [not_not] using hp.symm

theorem sigmaCompact_projection {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {p : E × D → Prop} (hp : RealExpRegion (E × D) p) :
    IsSigmaCompact {x | ∃ y, p (x,y)} := by
  have he : {x | ∃ y, p (x,y)} = Prod.fst '' {z | p z} := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩,by rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨y,h⟩⟩
  rw [he]
  exact hp.sigmaCompact_pair.1.image continuous_fst

theorem measurableSet_projection [MeasurableSpace E] [BorelSpace E]
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {p : E × D → Prop} (hp : RealExpRegion (E × D) p) : MeasurableSet {x | ∃ y, p (x,y)} :=
  sigmaMeasurable hp.sigmaCompact_projection

end SelmerRank.RealExpRegion
