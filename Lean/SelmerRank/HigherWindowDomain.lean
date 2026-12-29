import SelmerRank.HigherWindowTail
import SelmerRank.QuadricWeilBetaChoice
import SelmerRank.PfaffianWeilBetaChoice
import Mathlib.MeasureTheory.Group.LIntegral

/-! Finite translates of a Siegel cover and its compact truncation.
The compact body is indexed by a finite product of intervals. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherSiegel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {r : ℕ}
    {T : (Fin r → ℕ) → G} (B : BandData G T) {I : Type} [Fintype I] (δ : I → G)

def cover := ⋃ i, ⋃ u, δ i • band B u

def core (z x : ℝ) := ⋃ i, ⋃ u : {u : Fin r → ℕ // ¬ large z x u}, δ i • band B u.val

def outer (z x : ℝ) := ⋃ i, ⋃ u : {u : Fin r → ℕ // large z x u}, δ i • band B u.val

theorem finite_core {z : ℝ} (hz : 0 < z) (x : ℝ) :
    Finite {u : Fin r → ℕ // ¬ large z x u} := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x/z)
  have hf (u : {u : Fin r → ℕ // ¬ large z x u}) (i : Fin r) : u.val i < n := by
    have he : z * u.val i ≤ x := le_of_not_gt (fun h => u.property ⟨i,h⟩)
    have hl : (u.val i : ℝ) < n := ((le_div_iff₀' hz).mpr he).trans_lt hn
    exact_mod_cast hl
  exact Finite.of_injective (fun u i => (⟨u.val i,hf u i⟩ : Fin n))
    (fun _ _ he => Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i)))

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [Fintype I] in
theorem compact_piece (i : I) (u : Fin r → ℕ) : IsCompact (δ i • band B u) :=
  ((B.compact.mul isCompact_singleton).mul B.compactC).smul _

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem compact_core {z : ℝ} (hz : 0 < z) (x : ℝ) : IsCompact (core B δ z x) := by
  let := finite_core (r:=r) hz x
  exact isCompact_iUnion fun i => isCompact_iUnion fun u => compact_piece B δ i u.val

omit [SecondCountableTopology G] in
theorem cover_measurable : MeasurableSet (cover B δ) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun u => (compact_piece B δ i u).isClosed.measurableSet

omit [SecondCountableTopology G] in
theorem outer_measurable (z x : ℝ) : MeasurableSet (outer B δ z x) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun u => (compact_piece B δ i u.val).isClosed.measurableSet

omit [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [Fintype I] in
theorem split_cover (z x : ℝ) : cover B δ ⊆ core B δ z x ∪ outer B δ z x := by
  intro g hg
  obtain ⟨i,h⟩ := mem_iUnion.mp hg
  obtain ⟨u,hu⟩ := mem_iUnion.mp h
  by_cases h : large z x u
  · exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨u,h⟩,hu⟩⟩)
  · exact Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨u,h⟩,hu⟩⟩)

variable (μ : Measure G) [μ.IsHaarMeasure]

omit [μ.IsHaarMeasure] in
theorem domain (Γ : Subgroup G) [Countable Γ] [DiscreteTopology Γ]
    (h : ∀ g : G, ∃ γ : Γ, (γ:G)*g ∈ cover B δ) :
    ∃ F ⊆ cover B δ, MeasurableSet F ∧ IsFundamentalDomain Γ F μ := by
  exact discreteSubgroup_fundamentalDomain_subset μ Γ _ (cover_measurable B δ) h

omit [T2Space G] [SecondCountableTopology G] in
theorem outer_integral (z x : ℝ) (f : G → ℝ≥0∞) :
    (∫⁻ g in outer B δ z x, f g ∂μ) ≤
      ∑ i, ∫⁻ g in ⋃ u : {u : Fin r → ℕ // large z x u}, band B u.val, f (δ i * g) ∂μ := by
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  let e := Homeomorph.mulLeft (δ i)
  have he := (measurePreserving_mul_left μ (δ i)).setLIntegral_comp_emb
    e.measurableEmbedding f (⋃ u : {u : Fin r → ℕ // large z x u}, band B u.val)
  rw [Set.image_iUnion] at he
  exact he.ge

omit [T2Space G] [SecondCountableTopology G] in
theorem complement_integral (z x : ℝ) (F : Set G) (hF : F ⊆ cover B δ)
    (f : G → ℝ≥0∞) :
    (∫⁻ g in F \ core B δ z x, f g ∂μ) ≤
      ∑ i, ∫⁻ g in ⋃ u : {u : Fin r → ℕ // large z x u}, band B u.val, f (δ i * g) ∂μ := by
  refine (lintegral_mono_set (t:=outer B δ z x) ?_).trans (outer_integral B δ μ z x f)
  intro g hg
  exact (split_cover B δ z x (hF hg.1)).resolve_left hg.2

end SelmerRank.HigherSiegel
