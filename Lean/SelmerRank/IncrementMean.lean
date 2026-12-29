import SelmerRank.TestedIncrement

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

theorem PowerZero.weaken {f : ℝ → ℝ} {a b : ℝ}
    (hf : f =O[atTop] fun X : ℝ => X^(-a)) (hle : b ≤ a) :
    f =O[atTop] fun X : ℝ => X^(-b) := hf.trans (power_isBigO (neg_le_neg hle))

theorem PowerZero.congr {f g : ℝ → ℝ} (hf : PowerZero f) (he : f =ᶠ[atTop] g) :
    PowerZero g := by
  obtain ⟨d,hd,hf⟩ := hf
  exact ⟨d,hd,hf.congr' he EventuallyEq.rfl⟩

theorem PowerZero.add {f g : ℝ → ℝ} (hf : PowerZero f) (hg : PowerZero g) :
    PowerZero (fun X => f X + g X) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨min a b,lt_min ha hb,(PowerZero.weaken hf (min_le_left _ _)).add
    (PowerZero.weaken hg (min_le_right _ _))⟩

theorem testedIncrement_unit {m : ℕ} (hne : Populated F h)
    (he : PowerZero (weightAverage F h (testedIncrement F m m (fun _ _ => 1)))) :
    PowerZero (fun X => avg F h (selmerIncrement F m) X - (m:ℝ)) := by
  apply he.congr
  filter_upwards [hne] with X hX
  change mean (sample F h X) (fun E => 1 * (selmerIncrement F m E - (m:ℝ))) =
    mean (sample F h X) (selmerIncrement F m) - (m:ℝ)
  simp only [one_mul,mean_sub,mean_const _ hX]

theorem testedIncrement_prime {m : ℕ} (hm : m ≠ 4) (hne : Populated F h)
    (he : PowerZero (weightAverage F h (testedIncrement F m m (fun _ _ => 1)))) :
    PowerZero (fun X => selmerAverage F h m X - ((m:ℝ)+1)) := by
  apply (testedIncrement_unit F h hne he).congr
  filter_upwards [hne] with X hX
  change mean (sample F h X) (selmerIncrement F m) - (m:ℝ) =
    mean (sample F h X) (selmerSize F m) - ((m:ℝ)+1)
  have heq : selmerIncrement F m = fun E => selmerSize F m E - 1 := by
    funext E
    simp [selmerIncrement,hm]
  rw [heq,mean_sub,mean_const _ hX]
  ring

theorem meanGoal_of_testedIncrements (hne : Populated F h)
    (hfin : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∀ E, Finite (F.selmer m E))
    (he : ∀ m : ℕ, 2 ≤ m → m ≤ 5 →
      PowerZero (weightAverage F h (testedIncrement F m m (fun _ _ => 1)))) : MeanGoal F := by
  have h₂ : PowerZero (fun X => selmerAverage F h 2 X - 3) := by
    convert testedIncrement_prime F h (m:=2) (by decide) hne (he 2 (by decide) (by decide)) using 1
    norm_num
  have h₃ : PowerZero (fun X => selmerAverage F h 3 X - 4) := by
    convert testedIncrement_prime F h (m:=3) (by decide) hne (he 3 (by decide) (by decide)) using 1
    norm_num
  have h₅ : PowerZero (fun X => selmerAverage F h 5 X - 6) := by
    convert testedIncrement_prime F h (m:=5) (by decide) hne (he 5 (by decide) (by decide)) using 1
    norm_num
  have h₄ : PowerZero (fun X => selmerAverage F h 4 X - 7) := by
    apply ((testedIncrement_unit F h hne (he 4 (by decide) (by decide))).add h₂).congr
    filter_upwards with X
    change mean (sample F h X) (fun E => selmerSize F 4 E - selmerSize F 2 E) -
      ((4:ℕ):ℝ) + (mean (sample F h X) (selmerSize F 2) - 3) =
      mean (sample F h X) (selmerSize F 4) - 7
    rw [mean_sub]
    push_cast
    ring
  obtain ⟨a,ha,h₂⟩ := h₂
  obtain ⟨b,hb,h₃⟩ := h₃
  obtain ⟨c,hc,h₄⟩ := h₄
  obtain ⟨d,hd,h₅⟩ := h₅
  let t := min (min a b) (min c d)
  refine ⟨h,hne,hfin,t,lt_min (lt_min ha hb) (lt_min hc hd),?_,?_,?_,?_⟩
  · exact PowerZero.weaken h₂ (show t ≤ a by unfold t; grind)
  · exact PowerZero.weaken h₃ (show t ≤ b by unfold t; grind)
  · exact PowerZero.weaken h₄ (show t ≤ c by unfold t; grind)
  · exact PowerZero.weaken h₅ (show t ≤ d by unfold t; grind)

theorem populated_of_estimate {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hd : CountEstimate (fun X => ((sample F h X).card:ℝ)) c δ 1) :
    Populated F h := by
  have hp := (denominator_equiv hc hδ hd).eventually_pos
    ((eventually_gt_atTop (0:ℝ)).mono fun X hX => mul_pos hc (Real.rpow_pos_of_pos hX _))
  exact hp.mono fun X hX => Finset.card_pos.mp (by exact_mod_cast hX)

theorem actualMeanGoal_of_shells (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (hs : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → IncrementComparison ((actualConductorData hC).family negative)
      (actualFiniteCutoffs hA hC negative) m (fun _ _ => 1)) :
    MeanGoal ((actualConductorData hC).family negative) := by
  obtain ⟨_,hd,hden⟩ := actualDenominator_of_fixedExtension hBW hA hC hS hP negative
  have hfin := (uniform_selmer_bounds_of_local_inertia (actualConductorData hC) negative C hf hG
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  apply meanGoal_of_testedIncrements _ (actualFiniteCutoffs hA hC negative)
    (populated_of_estimate _ _ (centralCountConstant_positive hC hS) hd hden)
    (fun m hm => hfin m (by omega))
  exact fun m hm hm' => actualTestedIncrement hBW hA hC hS hP hR hI hG C hf negative _
    hm hm' (fun _ _ => by norm_num) (hs m hm hm')

end SelmerRank
