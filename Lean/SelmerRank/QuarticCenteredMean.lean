import SelmerRank.QuarticSelmerOrbits
import SelmerRank.CenteredShell

/-! Test the rational quartic count against the total raw pair count. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Matrix NumberField SelmerRank.ContentShell SelmerRank.QuarticDescent
open scoped Classical NumberField

namespace SelmerRank.QuarticComparison
variable {K : Type} [Field K] [NumberField K]

variable (hC : LocalConductorInput K)

def difference (r : ℝ) (U : ℝ → IsoClass K → ℝ) (X Z : ℝ) : ℝ :=
  letI : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  let A := fun c t => ∑ q ∈ exactRawSample hC (chosenContent c) X t, U X (pairClass q)
  ∑ c, (orbitShell hC U c X Z - r * (A c (2*Z) - A c Z))

theorem difference_eq (hm : HasseMinkowskiTernaryInput K)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2))
    (r : ℝ) (U : ℝ → IsoClass K → ℝ) (X Z : ℝ) :
    difference hC r U X Z = Centered.rawDifference hC 2 r U X Z := by
  unfold difference Centered.rawDifference
  apply Finset.sum_congr rfl
  intro c _
  rw [orbitShell_eq hC hm hfin]
  unfold contentShell
  simp only [Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]
  ring

theorem mean (negative : IsoClass K → Bool) (hBW : BarroeroWidmerInput)
    (hA : ClosedPointSupportBound K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (r : ℕ → ℝ) (hHM : HasseMinkowskiTernaryInput K)
    (hq : ∃ b D Z₀ : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ D ∧ 2 ≤ Z₀ ∧
      ∀ X Z : ℝ, 0 < X → Z₀ ≤ Z → |difference hC (r 2) (fun _ _ => 1) X Z| ≤ D*Z^b)
    (ho : ∀ m, 3 ≤ m → m ≤ 5 → Centered.UnitComparison hC m (r m))
    (ht : ∀ m, 2 ≤ m → m ≤ 5 → Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m (r m)) :
    MeanGoal ((actualConductorData hC).family negative) := by
  apply Centered.mean hC hBW hA hP hred hI C hf negative hS r _ ht
  intro m hm hm'
  by_cases h : m = 2
  · subst m
    have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
    unfold Centered.UnitComparison Centered.Comparison
    obtain ⟨b,D,Z₀,hb,hb',hd,hz,he⟩ := hq
    refine ⟨b,D,Z₀,hb,hb',hd,hz,fun X Z hx hZ => ?_⟩
    rw [← difference_eq hC hHM (hfin 2 (by decide) (by decide))]
    exact he X Z hx hZ
  · exact ho m (by omega) hm'

end SelmerRank.QuarticComparison
