import SelmerRank.HigherArchTestFamily
import SelmerRank.HigherArchFamilyBound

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

def parameterDomain (f : ClassGroup (𝓞 K) → ℝ → Labels K d k → ArchPair K → ℝ)
    (z : WindowParam K d k G) :=
  cutDomain (chosenContent z.1) z.2.2.1 (f z.1 z.2.1) z.2.2.2.2

theorem parameter_region (f : ClassGroup (𝓞 K) → ℝ → Labels K d k → ArchPair K → ℝ)
    (h : UniformRegion (fun p : (ClassGroup (𝓞 K) × ℝ × ℝ) × Option (Labels K d k) =>
      cutDomain (chosenContent p.1.1) p.1.2.2 (f p.1.1 p.1.2.1) p.2)) :
    UniformRegion (parameterDomain (G:=G) f) :=
  h.reindex (fun z : WindowParam K d k G => ((z.1,z.2.1,z.2.2.1),z.2.2.2.2))

theorem family_parameter (A : WindowParam K (d+1) k G → J → Set (Index (d+1) K → ℝ))
    (hA : UniformRegion (fun z : WindowParam K (d+1) k G × J => A z.1 z.2)) :
    ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × (Index (d+1) K → ℝ)) × (Fin n → ℝ)) → Prop,
      RealExpRegion _ F ∧ ∃ p : WindowParam K (d+1) k G → J → Fin m → ℝ,
      ∀ z j, region F (p z j) = A z j := by
  obtain ⟨m,n,F,hF,h⟩ := hA
  choose p hp using h
  exact ⟨m,n,F,hF,fun z j => p (z,j),fun z j => (hp (z,j)).symm⟩


abbrev ParamsFour (K : Type) [Field K] [NumberField K] (k : ℕ) :=
  WindowParam K 20 k (QuadricWeilBeta.Arch K)
abbrev ParamsFive (K : Type) [Field K] [NumberField K] (k : ℕ) :=
  WindowParam K 50 k (PfaffianWeilBeta.Arch K)

theorem parameter_four (hW : WeilPGL2Input K)
    (h : ClassGroup (𝓞 K) → ℝ → BranchFour K → QuadricWeilBeta.Arch K)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 20 k → ArchPair K → ℝ)
    (hf : UniformRegion (parameterDomain (G:=QuadricWeilBeta.Arch K) f)) :
    ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × (Index 20 K → ℝ)) × (Fin n → ℝ)) → Prop,
      RealExpRegion _ F ∧ ∃ p : ParamsFour K k → LayerFour K → Fin m → ℝ,
      (∀ z j, region F (p z j) = windowFour (h z.1 z.2.2.1) z.2.2.2.1 (pivotFour K)
        (parameterDomain f z) j) ∧
      ∀ z, ENNReal.ofReal (∑ j, (branchCount j.1.1:ℝ)⁻¹ * volume.real (region F (p z j))) ≤
        ENNReal.ofReal ((QuadricWeilBeta.gauge K (pivotFour K)).toReal *
          ‖HigherWeilLocalFactor.scalar QuadricWeilCalibration.sectionJacobian 4‖ ^ Module.finrank ℚ K) *
        volume (parameterDomain f z) := by
  let A (z : ParamsFour K k) := windowFour (h z.1 z.2.2.1) z.2.2.2.1 (pivotFour K)
    (parameterDomain f z)
  obtain ⟨hA,hV⟩ := family_mass_four hW (fun z : ParamsFour K k => h z.1 z.2.2.1)
    (fun z => z.2.2.2.1) (parameterDomain f) hf
    (fun z => cut_domain_regular (chosenContent z.1) z.2.2.1 (f z.1 z.2.1) z.2.2.2.2)
  obtain ⟨m,n,F,hF,p,hp⟩ := family_parameter (d:=19) A hA
  refine ⟨m,n,F,hF,p,hp,fun z => ?_⟩
  simp_rw [hp]
  exact hV z

theorem parameter_five (hW : WeilPGL2Input K)
    (h : ClassGroup (𝓞 K) → ℝ → PfaffianWeilBeta.Arch K)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → ArchPair K → ℝ)
    (hf : UniformRegion (parameterDomain (G:=PfaffianWeilBeta.Arch K) f)) :
    ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × (Index 50 K → ℝ)) × (Fin n → ℝ)) → Prop,
      RealExpRegion _ F ∧ ∃ p : ParamsFive K k → LayerFive K → Fin m → ℝ,
      (∀ z j, region F (p z j) = windowFive (h z.1 z.2.2.1) z.2.2.2.1 (pivotFive K)
        (parameterDomain f z) j) ∧
      ∀ z, ENNReal.ofReal (∑ j, ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹ *
        volume.real (region F (p z j))) ≤
        ENNReal.ofReal ((PfaffianWeilBeta.gauge K (pivotFive K)).toReal *
          ‖HigherWeilLocalFactor.scalar PfaffianWeilSection.sectionJacobian 5‖ ^ Module.finrank ℚ K) *
        volume (parameterDomain f z) := by
  let A (z : ParamsFive K k) := windowFive (h z.1 z.2.2.1) z.2.2.2.1 (pivotFive K)
    (parameterDomain f z)
  obtain ⟨hA,hV⟩ := family_mass_five hW (fun z : ParamsFive K k => h z.1 z.2.2.1)
    (fun z => z.2.2.2.1) (parameterDomain f) hf
  obtain ⟨m,n,F,hF,p,hp⟩ := family_parameter (d:=49) A hA
  refine ⟨m,n,F,hF,p,hp,fun z => ?_⟩
  simp_rw [hp]
  exact hV z

end SelmerRank.HigherRecord
