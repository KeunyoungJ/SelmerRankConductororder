import SelmerRank.HigherArchTestFamily
import SelmerRank.HigherArchFamilyExact
import SelmerRank.HigherArchParameter

/-! A uniform parameter for every choice of content, two shell
thresholds, translation and finite label, with the resulting active term. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {d k : ℕ} {G J : Type}

theorem cut_domain_finite (a : IntegralContent K) (Z : ℝ) (f : Labels K d k → ArchPair K → ℝ)
    (l : Option (Labels K d k)) : volume (cutDomain a Z f l) ≠ ⊤ := by
  have h : cutDomain a Z f l ⊆ {p | quarticShellSlice a Z p} := by
    cases l
    · exact Subset.rfl
    · exact fun _ hx => hx.1
  by_cases hz : 0 < Z
  · let Ω := fun _ : (ℝ × ArchPair K) × ℝ => (1:ℝ)=1
    have hΩ : RealExpRegion _ Ω := RealExpRegion.eq (RealExpScalar.const _) (RealExpScalar.const _)
    exact ne_top_of_le_ne_top (shellBase_volume_ne_top hΩ a Z hz 0)
      (measure_mono (fun p hp => ⟨h hp,0,rfl⟩))
  · have he : cutDomain a Z f l = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hv := h hp
      obtain ⟨_,hl,hu⟩ := (quarticShellSlice_iff a Z p).mp hv
      linarith
    rw [he,measure_empty]
    exact ENNReal.zero_ne_top

theorem parameter_exact_four (hW : WeilPGL2Input K)
    (h : ClassGroup (𝓞 K) → ℝ → BranchFour K → QuadricWeilBeta.Arch K)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 20 k → ArchPair K → ℝ)
    (hf : UniformRegion (parameterDomain (G:=QuadricWeilBeta.Arch K) f)) :
    ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × (Index 20 K → ℝ)) × (Fin n → ℝ)) → Prop,
      RealExpRegion _ F ∧ ∃ p : ParamsFour K k → LayerFour K → Fin m → ℝ,
      (∀ z j, region F (p z j) = windowFour (h z.1 z.2.2.1) z.2.2.2.1 (pivotFour K)
        (parameterDomain f z) j) ∧
      ∀ z, ENNReal.ofReal (∑ j, (branchCount j.1.1:ℝ)⁻¹ * volume.real (region F (p z j))) =
        ENNReal.ofReal ((QuadricWeilBeta.gauge K (pivotFour K)).toReal *
          ‖HigherWeilLocalFactor.scalar QuadricWeilCalibration.sectionJacobian 4‖ ^ Module.finrank ℚ K) *
        volume (parameterDomain f z) := by
  let A (z : ParamsFour K k) := windowFour (h z.1 z.2.2.1) z.2.2.2.1 (pivotFour K)
    (parameterDomain f z)
  obtain ⟨hA,hV⟩ := family_exact_four hW (fun z : ParamsFour K k => h z.1 z.2.2.1)
    (fun z => z.2.2.2.1) (parameterDomain f) hf
    (fun z => cut_domain_regular (chosenContent z.1) z.2.2.1 (f z.1 z.2.1) z.2.2.2.2)
    (fun _ => cut_domain_finite _ _ _ _)
  obtain ⟨m,n,F,hF,p,hp⟩ := family_parameter (d:=19) A hA
  refine ⟨m,n,F,hF,p,hp,fun z => ?_⟩
  simp_rw [hp]
  exact hV z

theorem parameter_exact_five (hW : WeilPGL2Input K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (h : ClassGroup (𝓞 K) → ℝ → PfaffianWeilBeta.Arch K)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → ArchPair K → ℝ)
    (hf : UniformRegion (parameterDomain (G:=PfaffianWeilBeta.Arch K) f)) :
    ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × (Index 50 K → ℝ)) × (Fin n → ℝ)) → Prop,
      RealExpRegion _ F ∧ ∃ p : ParamsFive K k → LayerFive K → Fin m → ℝ,
      (∀ z j, region F (p z j) = windowFive (h z.1 z.2.2.1) z.2.2.2.1 (pivotFive K)
        (parameterDomain f z) j) ∧
      ∀ z, ENNReal.ofReal (∑ j, ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹ *
        volume.real (region F (p z j))) =
        ENNReal.ofReal ((PfaffianWeilBeta.gauge K (pivotFive K)).toReal *
          ‖HigherWeilLocalFactor.scalar PfaffianWeilSection.sectionJacobian 5‖ ^ Module.finrank ℚ K) *
        volume (parameterDomain f z) := by
  let A (z : ParamsFive K k) := windowFive (h z.1 z.2.2.1) z.2.2.2.1 (pivotFive K)
    (parameterDomain f z)
  obtain ⟨hA,hV⟩ := family_exact_five hW hInv hD N₀ hB (fun z : ParamsFive K k => h z.1 z.2.2.1)
    (fun z => z.2.2.2.1) (parameterDomain f) hf
    (fun z => cut_domain_regular (chosenContent z.1) z.2.2.1 (f z.1 z.2.1) z.2.2.2.2)
    (fun _ => cut_domain_finite _ _ _ _)
  obtain ⟨m,n,F,hF,p,hp⟩ := family_parameter (d:=49) A hA
  refine ⟨m,n,F,hF,p,hp,fun z => ?_⟩
  simp_rw [hp]
  exact hV z

end SelmerRank.HigherRecord

