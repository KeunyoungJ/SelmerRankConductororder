import SelmerRank.QuarticMixedSection
import SelmerRank.RealExpProjection
import SelmerRank.QuarticArchWindowBounds

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open WeierstrassCurve NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]

abbrev ArchSectionMatrix (K : Type) [Field K] := InfinitePlace K → Fin 5 → Fin 5 → ℂ
abbrev ArchCutWitness (K : Type) [Field K] [NumberField K] := ArchPair K × ArchSectionWitness K

def archActionMatrix (g : QuarticArchGroup K) : ArchSectionMatrix K :=
  fun v i j => Completion.extensionEmbedding v (quarticArchWindowBasisImage g v j i)

def archMatrixAction (M : ArchSectionMatrix K) (f : QuarticArchComplexCoefficients K) :
    QuarticArchComplexCoefficients K := fun v i => ∑ j, M v i j * f v j

theorem archMatrixAction_apply (g : QuarticArchGroup K) (f : QuarticArchSpace K) :
    archMatrixAction (archActionMatrix g) (quarticArchComplexCoefficients f) =
      quarticArchComplexCoefficients (g • f) := by
  funext v i
  have he (r : BinaryQuartic v.Completion) (j : Fin 5) :
      (r.map (Completion.extensionEmbedding v)).coeffs j =
        Completion.extensionEmbedding v (r.coeffs j) := by fin_cases j <;> rfl
  simp only [archMatrixAction,archActionMatrix,quarticArchComplexCoefficients,he,
    quarticArchWindowBasisImage_action,map_sum,map_mul]

/-- The existential witnesses are the invariant pair, the section coefficients and
the compact-window coordinates. Inputs M = archActionMatrix (g⁻¹) and f are independent. -/
def archWindowCutGraph (σ b : ArchSectionLabels K) (Z T s : ℝ) (M : ArchSectionMatrix K)
    (f : QuarticArchComplexCoefficients K) (u : ArchCutWitness K) : Prop :=
  u.1 ∈ archConductorCut Z T ∧ archSectionWindowGraph σ b
    (archMixedCoordinates u.1.1) (archMixedCoordinates u.1.2) s (archMatrixAction M f) u.2

def archWindowCut (σ b : ArchSectionLabels K) (Z T s : ℝ) (M : ArchSectionMatrix K)
    (f : QuarticArchComplexCoefficients K) : Prop :=
  ∃ u, archWindowCutGraph σ b Z T s M f u

omit [NumberField K] in
theorem archPlaceGraph_allowed (v : InfinitePlace K) (A B : ℂ) (s : ℝ) (b : Bool) (f : Fin 5 → ℂ)
    (h : archPlaceGraph v b A B s f) : archLabelAllowed v (archSignLabel v A B) b := by
  by_cases hv : v.IsReal
  · rw [archPlaceGraph,ite_eq_left hv] at h
    simp only [archLabelAllowed,archSignLabel,ite_eq_left hv,decide_eq_true_eq]
    exact h.2.2.2.2.2.1
  · rw [archPlaceGraph,ite_eq_right hv] at h
    rw [archLabelAllowed,ite_eq_right hv]
    exact h.1

def archActualWindow (σ b : ArchSectionLabels K) (p : ArchPair K) (hp : archRegular p)
    (s : ℝ) (hs : 0 < s) (g : QuarticArchGroup K) (f : QuarticArchSpace K) : Prop :=
  letI : ∀ v, (archPairCurve p v).IsElliptic :=
    archPairCurve_elliptic p (fun v => (hp v).2.2)
  ∃ c : ArchSectionIndex (archSignVector (archPairCurve p)),
    archSignVector (archPairCurve p) = σ ∧ (fun v => (c v).val) = b ∧
      g⁻¹ • f ∈ quarticArchSmallWindowOrbit (uniformArchTuple (archPairCurve p) s hs c)

theorem archWindowCut_iff (σ b : ArchSectionLabels K) (Z T s : ℝ) (hs : 0 < s)
    (g : QuarticArchGroup K) (f : QuarticArchSpace K) :
    archWindowCut σ b Z T s (archActionMatrix g⁻¹) (quarticArchComplexCoefficients f) ↔
      ∃ (p : ArchPair K) (hp : p ∈ archConductorCut Z T), archActualWindow σ b p hp.1.1 s hs g f := by
  have he (p : ArchPair K) (hp : archRegular p) :
      archSectionWindow σ b (archMixedCoordinates p.1) (archMixedCoordinates p.2) s
        (quarticArchComplexCoefficients (g⁻¹ • f)) ↔ archActualWindow σ b p hp s hs g f := by
    let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
    rw [←archCoordinatesA_pair p,←archCoordinatesB_pair p]
    constructor
    · rintro ⟨w,hw,hx⟩
      let c : ArchSectionIndex (archSignVector (archPairCurve p)) :=
        fun v => ⟨b v,archPlaceGraph_allowed _ _ _ _ _ _ (hw v).2⟩
      have hσ : archSignVector (archPairCurve p) = σ := funext fun v => (hw v).1
      refine ⟨c,hσ,rfl,(archSectionWindow_iff (uniformArchTuple_graph (archPairCurve p) s hs c) _).mp ?_⟩
      rw [←hσ] at hw
      exact ⟨w,hw,hx⟩
    · rintro ⟨c,rfl,rfl,hc⟩
      exact (archSectionWindow_iff (uniformArchTuple_graph (archPairCurve p) s hs c) _).mpr hc
  unfold archWindowCut archWindowCutGraph
  rw [archMatrixAction_apply]
  constructor
  · rintro ⟨⟨p,w⟩,hp,hw⟩
    exact ⟨p,hp,(he p hp.1.1).mp ⟨w,hw⟩⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨w,hw⟩ := (he p hp.1.1).mpr h
    exact ⟨⟨p,w⟩,hp,hw⟩

section Definability
variable {E : Type} [AddCommGroup E] [Module ℝ E]

omit [NumberField K] in
theorem archMatrixAction_definable (M : E → ArchSectionMatrix K)
    (f : E → QuarticArchComplexCoefficients K)
    (hM : ∀ v i j, RealExpComplex E (fun z => M z v i j))
    (hf : ∀ v i, RealExpComplex E (fun z => f z v i)) (v : InfinitePlace K) (i : Fin 5) :
    RealExpComplex E (fun z => archMatrixAction (M z) (f z) v i) := by
  have h (j : Fin 5) := (hM v i j).mul (hf v j)
  constructor
  · simpa only [archMatrixAction,Complex.re_sum] using
      RealExpScalar.sum Finset.univ _ (fun j _ => (h j).1)
  · simpa only [archMatrixAction,Complex.im_sum] using
      RealExpScalar.sum Finset.univ _ (fun j _ => (h j).2)

theorem archWindowCutGraph_definable (σ b : ArchSectionLabels K) (Z T s : E → ℝ)
    (M : E → ArchSectionMatrix K) (f : E → QuarticArchComplexCoefficients K)
    (hZ : RealExpScalar E Z) (hT : RealExpScalar E T) (hs : RealExpScalar E s)
    (hM : ∀ v i j, RealExpComplex E (fun z => M z v i j))
    (hf : ∀ v i, RealExpComplex E (fun z => f z v i)) :
    RealExpRegion (E × ArchCutWitness K) (fun z => archWindowCutGraph σ b (Z z.1) (T z.1)
      (s z.1) (M z.1) (f z.1) z.2) := by
  let e := LinearMap.fst ℝ E (ArchCutWitness K)
  let t := LinearMap.snd ℝ E (ArchCutWitness K)
  let p := (LinearMap.fst ℝ (ArchPair K) (ArchSectionWitness K)).comp t
  let w := (LinearMap.snd ℝ (ArchPair K) (ArchSectionWitness K)).comp t
  let a := (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K)).comp p
  let d := (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K)).comp p
  let r := (LinearMap.fst ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp w
  let x := (LinearMap.snd ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp w
  let pr (n : ℕ) (v : InfinitePlace K) (i : Fin n) :
      (InfinitePlace K → Fin n → ℂ) →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℂ) i).comp
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K => Fin n → ℂ) v)
  have h := archMatrixAction_definable M f hM hf
  refine RealExpRegion.and ((archDomain_definable.comp p).and
    ((RealExpRegion.lt (archHeight_definable.comp p) (hZ.comp e)).and
      (RealExpRegion.lt ((archHeight_definable.comp p).mul (archRatio_definable.comp p)) (hT.comp e)))) ?_
  exact archSectionWindowGraph_definable σ b (archMixedCoordinates ∘ a) (archMixedCoordinates ∘ d)
    (s ∘ e) (fun z => archMatrixAction (M (e z)) (f (e z))) w
    (fun v => RealExpComplex.linear ((archMixedLinear v).comp a))
    (fun v => RealExpComplex.linear ((archMixedLinear v).comp d)) (hs.comp e)
    (fun v i => ⟨(h v i).1.comp e,(h v i).2.comp e⟩)
    (fun v i => RealExpComplex.linear ((pr 5 v i).comp r))
    (fun v i => RealExpComplex.linear ((pr 3 v i).comp x))

end Definability

section Measure
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem archWindowCut_measurable (σ b : ArchSectionLabels K) (Z T s : E → ℝ)
    (M : E → ArchSectionMatrix K) (f : E → QuarticArchComplexCoefficients K)
    (hZ : RealExpScalar E Z) (hT : RealExpScalar E T) (hs : RealExpScalar E s)
    (hM : ∀ v i j, RealExpComplex E (fun z => M z v i j))
    (hf : ∀ v i, RealExpComplex E (fun z => f z v i)) :
    MeasurableSet {z | archWindowCut σ b (Z z) (T z) (s z) (M z) (f z)} :=
  (archWindowCutGraph_definable σ b Z T s M f hZ hT hs hM hf).measurableSet_projection

theorem archProjectedWeight_measurable (σ b : ArchSectionLabels K)
    (A B : E → ArchSectionCoordinates K) (s : E → ℝ)
    (f : E → QuarticArchComplexCoefficients K)
    (ha : ∀ v, RealExpComplex E (fun z => A z v)) (hb : ∀ v, RealExpComplex E (fun z => B z v))
    (hs : RealExpScalar E s) (hf : ∀ v i, RealExpComplex E (fun z => f z v i)) :
    Measurable (fun z => archProjectedWeight σ b (A z) (B z) (s z) (f z)) := by
  obtain ⟨G,hG,he⟩ := archSectionWindow_projected σ b A B s f ha hb hs hf
  have h : MeasurableSet {z | archSectionWindow σ b (A z) (B z) (s z) (f z)} := by
    simp_rw [he]
    exact hG.measurableSet_projection
  exact Measurable.ite h measurable_const measurable_const

end Measure
end SelmerRank.QuarticPoint
