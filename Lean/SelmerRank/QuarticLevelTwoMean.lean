import SelmerRank.QuarticBodyRatio

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.QuarticComparison
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)

theorem unitComparison_of_arithmeticSaving (hHM : HasseMinkowskiTernaryInput K)
    (hfin : ∀ E : IsoClass K,Finite (SelmerClasses (shortCurve E.out) 2))
    (r : ℝ)
    (hq : ∃ b D Z₀ : ℝ, 0<b ∧ b<5/6 ∧ 0≤D ∧ 2≤Z₀ ∧
      ∀ X Z : ℝ,0<X → Z₀≤Z → |arithmeticDifference hC r (fun _ _=>1) X Z|≤D*Z^b) :
    Centered.UnitComparison hC 2 r := by
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := hq
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
  intro X Z hX hZ
  rw [←difference_eq hC hHM hfin,←arithmeticDifference_eq hC hHM hfin]
  exact h X Z hX hZ

theorem levelTwoHeightIncrementLimit (negative : IsoClass K→Bool) (hBW : BarroeroWidmerInput)
    (hA : ClosedPointSupportBound K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (h2 : Centered.UnitComparison hC 2 2) :
    HeightIncrementLimit ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) 2 := by
  exact (Centered.calibrated hC hBW hA hP hred hI C hf negative hS
    (m:=2) (by decide) (by decide) h2 (.inl (by norm_num))).2

/-- The conductor-ordered level-two mean and its power-saving error. -/
theorem levelTwoConductorMean (negative : IsoClass K → Bool) (hBW : BarroeroWidmerInput)
    (hA : ClosedPointSupportBound K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (h2 : Centered.UnitComparison hC 2 2) :
    let F := (actualConductorData hC).family negative
    let h := actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative
    Populated F h ∧ (∀ E, Finite (F.selmer 2 E)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ErrorAt F h δ 2 3 := by
  let hV : OpenAITheoremAForFixedExtension K := fixedExtension_of_supportBound hA
  let F := (actualConductorData hC).family negative
  let h := actualFiniteCutoffs hV hC negative
  obtain ⟨_, hd, hden⟩ := actualDenominator_of_fixedExtension hBW hV hC hS hP negative
  have hpop : Populated F h :=
    populated_of_estimate F h (centralCountConstant_positive hC hS) hd hden
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  have ho := Centered.unit hC negative h hBW hV hS hP h2
  have hu := ho.to_unit_actualMultiplication hC negative hred hI C hf h (by decide) (by decide)
  have hs := hu.to_common_actualMultiplication hC negative hBW hV hS hP hred hI C hf
    (by decide) (by decide)
  have hi := hs.saving hC negative h (fun _ _ => by norm_num)
  have he := actualTestedIncrement_actualMultiplication hBW hV hC hS hP hred hI C hf
    negative h (m := 2) (by decide) (by decide) (U := fun _ _ => 1)
    (fun _ _ => by norm_num) (by exact_mod_cast hi)
  have hm : PowerZero (fun X => selmerAverage F h 2 X - 3) := by
    convert testedIncrement_prime F h (m := 2) (by decide) hpop he using 1
    norm_num
  exact ⟨hpop, hfin 2 (by decide) (by decide), hm⟩

theorem mean_of_levelTwoComparison (negative : IsoClass K→Bool) (hBW : BarroeroWidmerInput)
    (hA : ClosedPointSupportBound K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (h2 : Centered.UnitComparison hC 2 2) (r : ℕ→ℝ)
    (ho : ∀ m,3≤m → m≤5 → Centered.UnitComparison hC m (r m))
    (ht : ∀ m,3≤m → m≤5 → ContentShell.Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m (r m)) :
    MeanGoal ((actualConductorData hC).family negative) := by
  let s (m : ℕ) : ℝ := if m=2 then 2 else r m
  apply Centered.mean hC hBW hA hP hred hI C hf negative hS s
  · intro m hm hm'
    by_cases h : m=2
    · subst m
      simpa [s] using h2
    · simpa [s,h] using ho m (by omega) hm'
  · intro m hm hm'
    by_cases h : m=2
    · subst m
      exact .inl (by norm_num [s])
    · simpa [s,h] using ht m (by omega) hm'

end SelmerRank.QuarticComparison
