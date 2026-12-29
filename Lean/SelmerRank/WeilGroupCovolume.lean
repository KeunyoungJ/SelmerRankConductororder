import SelmerRank.DiscreteGroupFundamentalDomain
import Mathlib.MeasureTheory.Group.Measure

/-! A positive finite mass on Borel selectors for a discrete subgroup identifies
the left-invariant measure as Haar and computes mathlib's covolume. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace SelmerRank.WeilGroupCovolume

variable {X G : Type} [Group X] [Group G] [TopologicalSpace X] [IsTopologicalGroup X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem haar_and_covolume (δ : G →* X) (μ : Measure X)
    [DiscreteTopology δ.range] (hδ : Function.Injective δ)
    (hl : ∀ a : X, MeasurePreserving (fun x => a*x) μ μ)
    {c : ℝ≥0∞} (h₀ : c ≠ 0) (hfin : c ≠ ⊤)
    (hm : ∀ {D : Set X}, MeasurableSet D → (∀ x : X, ∃! g, δ g * x ∈ D) → μ D = c) :
    μ.IsHaarMeasure ∧ MeasureTheory.covolume δ.range X μ = c := by
  let : μ.IsMulLeftInvariant := ⟨fun a => (hl a).map_eq⟩
  let : Countable δ.range := countable_of_Lindelof_of_discrete
  obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows δ.range
  let D := subgroupFundamentalSet δ.range U
  have hmD : MeasurableSet D := subgroupFundamentalSet_measurable δ.range U hU
  have hsel := subgroupFundamentalSet_existsUnique δ.range U hcov hsep
  have hD : μ D = c := by
    apply hm hmD
    intro x
    obtain ⟨a,ha,hu⟩ := hsel x
    obtain ⟨g,hg⟩ := a.property
    refine ⟨g,by change δ g * x ∈ D; rw [hg]; exact ha,?_⟩
    intro b hb
    exact hδ ((congrArg Subtype.val (hu ⟨δ b,b,rfl⟩ hb)).trans hg.symm)
  have hFund : IsFundamentalDomain δ.range D μ :=
    IsFundamentalDomain.mk' hmD.nullMeasurableSet hsel
  refine ⟨?_,(hFund.covolume_eq_volume μ).trans hD⟩
  have hex : ∃ n, (U n).Nonempty := by
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (show (1:X) ∈ ⋃ n,U n by rw [hcov]; exact mem_univ _)
    exact ⟨n,1,hn⟩
  have hsub : U (Nat.find hex) ⊆ D := by
    intro x hx
    refine mem_iUnion.mpr ⟨Nat.find hex,hx,?_⟩
    intro h
    obtain ⟨m,γ,hγ⟩ := mem_iUnion.mp h
    exact Nat.find_min hex m.property ⟨_,hγ⟩
  have hsmall : μ (U (Nat.find hex)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) (by rw [hD]; exact hfin.lt_top)).ne
  refine {
    lt_top_of_isCompact := fun _ hK =>
      measure_lt_top_of_isCompact_of_isMulLeftInvariant _ (hU _) (Nat.find_spec hex) hsmall hK
    toIsOpenPosMeasure := ⟨?_⟩ }
  rintro V hV ⟨v,hv⟩
  let W (a : X) := (fun x => a*x) ⁻¹' V
  have hW (a : X) : IsOpen (W a) := hV.preimage (continuous_const.mul continuous_id)
  have hw : (univ : Set X) ⊆ ⋃ a, W a := by
    intro x _
    exact mem_iUnion.mpr ⟨v*x⁻¹,by simpa only [W,mem_preimage,inv_mul_cancel_right] using hv⟩
  obtain ⟨u,hu⟩ := isLindelof_univ.indexed_countable_subcover W hW hw
  refine fun h => h₀ (hD.symm.trans ?_)
  refine measure_mono_null ((subset_univ D).trans hu) (measure_iUnion_null fun n => ?_)
  exact ((hl _).measure_preimage hV.measurableSet.nullMeasurableSet).trans h

end SelmerRank.WeilGroupCovolume
