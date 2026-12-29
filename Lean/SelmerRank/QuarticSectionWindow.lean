import SelmerRank.QuarticSectionGraph

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField NumberField.InfinitePlace
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint

variable {K : Type} [Field K] [NumberField K]

abbrev ArchSectionCoordinates (K : Type) [Field K] := InfinitePlace K → ℂ
abbrev ArchSectionLabels (K : Type) [Field K] := InfinitePlace K → Bool
abbrev ArchSectionWitness (K : Type) [Field K] :=
  QuarticArchComplexCoefficients K × QuarticArchComplexParameters K

/-- The sign label is true at complex places and at three-root real places. -/
def archSignLabel (v : InfinitePlace K) (A B : ℂ) : Bool :=
  if v.IsReal then decide (threeReal A.re B.re) else true

def archPlaceGraph (v : InfinitePlace K) (b : Bool) (A B : ℂ) (s : ℝ) (r : Fin 5 → ℂ) : Prop :=
  if v.IsReal then A.im = 0 ∧ B.im = 0 ∧ (∀ i, (r i).im = 0) ∧
    archRealGraph A.re B.re s b (BinaryQuartic.ofCoeffs (fun i => (r i).re))
  else b = false ∧ archComplexGraph A B s (BinaryQuartic.ofCoeffs r)

omit [NumberField K] in
theorem archPlaceGraph_unique (v : InfinitePlace K) (b : Bool) (A B : ℂ) (s : ℝ)
    (r r' : Fin 5 → ℂ) (h : archPlaceGraph v b A B s r) (h' : archPlaceGraph v b A B s r') :
    r = r' := by
  unfold archPlaceGraph at h h'
  by_cases hv : v.IsReal
  · rw [ite_eq_left hv] at h h'
    have he := congrArg BinaryQuartic.coeffs (h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.symm)
    rw [BinaryQuartic.coeffs_ofCoeffs,BinaryQuartic.coeffs_ofCoeffs] at he
    exact funext fun i => Complex.ext (congrFun he i) ((h.2.2.1 i).trans (h'.2.2.1 i).symm)
  · rw [ite_eq_right hv] at h h'
    simpa only [BinaryQuartic.coeffs_ofCoeffs] using
      congrArg BinaryQuartic.coeffs (h.2.2.2.trans h'.2.2.2.symm)

def archTupleGraph (σ b : ArchSectionLabels K) (A B : ArchSectionCoordinates K) (s : ℝ)
    (r : QuarticArchComplexCoefficients K) : Prop :=
  ∀ v, archSignLabel v (A v) (B v) = σ v ∧ archPlaceGraph v (b v) (A v) (B v) s (r v)

omit [NumberField K] in
theorem archTupleGraph_unique {σ b : ArchSectionLabels K} {A B : ArchSectionCoordinates K} {s : ℝ}
    {r r' : QuarticArchComplexCoefficients K} (h : archTupleGraph σ b A B s r)
    (h' : archTupleGraph σ b A B s r') : r = r' :=
  funext fun v => archPlaceGraph_unique v _ _ _ _ _ _ (h v).2 (h' v).2

def archSectionWindowGraph (σ b : ArchSectionLabels K) (A B : ArchSectionCoordinates K) (s : ℝ)
    (f : QuarticArchComplexCoefficients K) (w : ArchSectionWitness K) : Prop :=
  archTupleGraph σ b A B s w.1 ∧ quarticArchWindowGraph w.1 f w.2

/-- Projection of a quantifier-free graph, with no closure assumption on RealExpRegion. -/
def archSectionWindow (σ b : ArchSectionLabels K) (A B : ArchSectionCoordinates K) (s : ℝ)
    (f : QuarticArchComplexCoefficients K) : Prop :=
  ∃ w, archSectionWindowGraph σ b A B s f w

theorem archSectionWindow_iff {σ b : ArchSectionLabels K} {A B : ArchSectionCoordinates K} {s : ℝ}
    {r : QuarticArchSpace K} (hr : archTupleGraph σ b A B s (quarticArchComplexCoefficients r))
    (f : QuarticArchSpace K) :
    archSectionWindow σ b A B s (quarticArchComplexCoefficients f) ↔ f ∈ quarticArchSmallWindowOrbit r := by
  rw [quarticArchSmallWindowOrbit_iff_graph]
  constructor
  · rintro ⟨⟨r',x⟩,hr',hx⟩
    exact ⟨x,(archTupleGraph_unique hr' hr) ▸ hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨⟨_,x⟩,hr,hx⟩

section Definability
variable {E : Type} [AddCommGroup E] [Module ℝ E]

omit [NumberField K] in
theorem archSignLabel_definable (v : InfinitePlace K) (σ : Bool) (A B : E → ℂ)
    (ha : RealExpComplex E A) (hb : RealExpComplex E B) :
    RealExpRegion E (fun z => archSignLabel v (A z) (B z) = σ) := by
  unfold archSignLabel
  by_cases hv : v.IsReal
  · cases σ <;> simp only [ite_eq_left hv,decide_eq_false_iff_not,decide_eq_true_eq]
    · exact (threeReal_definable ha.1 hb.1).not
    · exact threeReal_definable ha.1 hb.1
  · cases σ <;> simp only [ite_eq_right hv,Bool.true_eq_false,eq_self]
    · simpa using (RealExpRegion.truth (E:=E)).not
    · exact RealExpRegion.truth

omit [NumberField K] in
theorem archPlaceGraph_definable (v : InfinitePlace K) (b : Bool)
    (A B : E → ℂ) (s : E → ℝ) (r : E → Fin 5 → ℂ)
    (ha : RealExpComplex E A) (hb : RealExpComplex E B) (hs : RealExpScalar E s)
    (hr : ∀ i, RealExpComplex E (fun z => r z i)) :
    RealExpRegion E (fun z => archPlaceGraph v b (A z) (B z) (s z) (r z)) := by
  unfold archPlaceGraph
  by_cases hv : v.IsReal
  · simp only [ite_eq_left hv]
    exact (RealExpRegion.eq ha.2 (.const 0)).and ((RealExpRegion.eq hb.2 (.const 0)).and
      ((RealExpRegion.all _ (fun i => RealExpRegion.eq (hr i).2 (.const 0))).and
        (archRealGraph_definable b _ _ _ _ ha.1 hb.1 hs (fun i => (hr i).1))))
  · simp only [ite_eq_right hv]
    refine RealExpRegion.and ?_ (archComplexGraph_definable A B s r ha hb hs hr)
    cases b
    · simp only [eq_self]
      exact RealExpRegion.truth
    · simpa using (RealExpRegion.truth (E:=E)).not

theorem archSectionWindowGraph_definable (σ b : ArchSectionLabels K)
    (A B : E → ArchSectionCoordinates K) (s : E → ℝ)
    (f : E → QuarticArchComplexCoefficients K) (w : E → ArchSectionWitness K)
    (ha : ∀ v, RealExpComplex E (fun z => A z v)) (hb : ∀ v, RealExpComplex E (fun z => B z v))
    (hs : RealExpScalar E s) (hf : ∀ v i, RealExpComplex E (fun z => f z v i))
    (hr : ∀ v i, RealExpComplex E (fun z => (w z).1 v i))
    (hx : ∀ v i, RealExpComplex E (fun z => (w z).2 v i)) :
    RealExpRegion E (fun z => archSectionWindowGraph σ b (A z) (B z) (s z) (f z) (w z)) := by
  refine RealExpRegion.and (RealExpRegion.all _ ?_)
    (quarticArchWindowGraph_definable (fun z => (w z).1) f (fun z => (w z).2) hr hf hx)
  intro v
  exact (archSignLabel_definable v (σ v) _ _ (ha v) (hb v)).and
    (archPlaceGraph_definable v (b v) _ _ _ _ (ha v) (hb v) hs (hr v))

theorem archSectionWindow_projected (σ b : ArchSectionLabels K)
    (A B : E → ArchSectionCoordinates K) (s : E → ℝ)
    (f : E → QuarticArchComplexCoefficients K)
    (ha : ∀ v, RealExpComplex E (fun z => A z v)) (hb : ∀ v, RealExpComplex E (fun z => B z v))
    (hs : RealExpScalar E s) (hf : ∀ v i, RealExpComplex E (fun z => f z v i)) :
    ∃ G : E × ArchSectionWitness K → Prop, RealExpRegion _ G ∧
      ∀ z, archSectionWindow σ b (A z) (B z) (s z) (f z) ↔ ∃ w, G (z,w) := by
  let e := LinearMap.fst ℝ E (ArchSectionWitness K)
  let p := LinearMap.snd ℝ E (ArchSectionWitness K)
  let r := (LinearMap.fst ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp p
  let x := (LinearMap.snd ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp p
  let pr (n : ℕ) (v : InfinitePlace K) (i : Fin n) :
      (InfinitePlace K → Fin n → ℂ) →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℂ) i).comp
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K => Fin n → ℂ) v)
  refine ⟨fun z => archSectionWindowGraph σ b (A z.1) (B z.1) (s z.1) (f z.1) z.2,
    ?_,fun _ => Iff.rfl⟩
  exact archSectionWindowGraph_definable σ b (A ∘ e) (B ∘ e) (s ∘ e) (f ∘ e) p
    (fun v => ⟨(ha v).1.comp e,(ha v).2.comp e⟩)
    (fun v => ⟨(hb v).1.comp e,(hb v).2.comp e⟩) (hs.comp e)
    (fun v i => ⟨(hf v i).1.comp e,(hf v i).2.comp e⟩)
    (fun v i => RealExpComplex.linear ((pr 5 v i).comp r))
    (fun v i => RealExpComplex.linear ((pr 3 v i).comp x))

end Definability
end SelmerRank.QuarticPoint
