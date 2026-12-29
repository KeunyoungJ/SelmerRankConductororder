import SelmerRank.WeilBetaMass

/-! A scalar normalizing the global measure can be put outside the sum of
archimedean covolumes. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace SelmerRank.WeilBeta

variable {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X]
  {μ ν : Measure X} {c : ℝ≥0∞}

theorem haar_of_scale [IsTopologicalGroup X] [BorelSpace X] [μ.IsHaarMeasure]
    (he : μ = c • ν) (hc : c ≠ 0) (hf : c ≠ ⊤) : ν.IsHaarMeasure := by
  have h : ν = c⁻¹ • μ := by rw [he,smul_smul,ENNReal.inv_mul_cancel hc hf,one_smul]
  rw [h]
  exact Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hc)

theorem scale [IsTopologicalGroup X] [BorelSpace X] [SecondCountableTopology X]
    (Γ : Subgroup X) [DiscreteTopology Γ] [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant]
    (he : μ = c • ν) :
    MeasureTheory.covolume Γ X μ = c * MeasureTheory.covolume Γ X ν := by
  let : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨V,hV,hcov,hsep⟩ := discreteSubgroup_countable_windows Γ
  have hm := subgroupFundamentalSet_measurable Γ V hV
  have h := subgroupFundamentalSet_existsUnique Γ V hcov hsep
  have hM : IsFundamentalDomain Γ (subgroupFundamentalSet Γ V) μ :=
    IsFundamentalDomain.mk' hm.nullMeasurableSet h
  have hN : IsFundamentalDomain Γ (subgroupFundamentalSet Γ V) ν :=
    IsFundamentalDomain.mk' hm.nullMeasurableSet h
  rw [hM.covolume_eq_volume _,hN.covolume_eq_volume _,he,Measure.smul_apply,smul_eq_mul]

variable {G A B : Type} [Group G] [Group A] [Group B]
  [MeasurableSpace A] [MeasurableSpace B]
  [TopologicalSpace A] [IsTopologicalGroup A] [BorelSpace A] [T1Space A]
  [TopologicalSpace B] [IsTopologicalGroup B] [BorelSpace B] [T1Space B]
  [SecondCountableTopology A] [SecondCountableTopology B]
  {δ : G →* A × B} {U : Subgroup B} {β : Classes δ U → B}

theorem covolume_scaled {ρ η : Measure (A × B)} [ρ.IsHaarMeasure]
    (he : ρ = c • η) (hc : c ≠ 0) (hf : c ≠ ⊤)
    (hδ : Function.Injective (arch δ)) [DiscreteTopology δ.range]
    (ho : IsOpen (U : Set B)) (hU : IsCompact (U : Set B))
    (hβ : ∀ q, classOf δ U (β q) = q) :
    MeasureTheory.covolume δ.range (A × B) ρ =
      c * ∑' q : Classes δ U, MeasureTheory.covolume (lattice δ U (β q)) A (archMeasure η U) := by
  let := haar_of_scale he hc hf
  rw [scale δ.range he,covolume_of_reps η hδ ho hU hβ]

end SelmerRank.WeilBeta
