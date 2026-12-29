import SelmerRank.FixedFieldVojta
import SelmerRank.GoodDivisionFibers
import SelmerRank.PowerSelmerFinite
import SelmerRank.MatchingLimit

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- The moment is available independently of every Selmer bound and central
count once the general fixed-field Vojta interface is supplied. -/
theorem actualHeightMoment (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    {s : ℝ} (hs : 1 < s) :
    Summable (heightMoment ((actualConductorData hC).family negative) correctedHeight s) :=
  (actualConductorData hC).heightMoment_of_markedConvergence negative
    powerSelmerFiniteness_proved.square (markedSeriesConvergence_of_fixedExtension hA) hs

theorem actualFiniteCutoffs (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    (negative : IsoClass K → Bool) : FiniteCutoffs ((actualConductorData hC).family negative) :=
  (actualConductorData hC).finiteCutoffs_of_markedConvergence negative powerSelmerFiniteness_proved
    (markedSeriesConvergence_of_fixedExtension hA)

/-- The remaining central count has its actual conductor, height and
Selmer groups. All the arithmetic inputs for the tails are named. -/
theorem actualMeanGoal_of_central (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool)
    {γ c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (hcentral : ∀ h : FiniteCutoffs ((actualConductorData hC).family negative),
      ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      CountEstimate (fun X => ∑ E ∈ centralSample ((actualConductorData hC).family negative) h correctedHeight X (X^(1+γ)),
        selmerSize ((actualConductorData hC).family negative) m E) c δ (meanCoefficient m)) :
    MeanGoal ((actualConductorData hC).family negative) :=
  (actualConductorData hC).meanGoal_of_markedConvergence_and_central negative
    powerSelmerFiniteness_proved (markedSeriesConvergence_of_fixedExtension hA) C hf hG
    (goodAt_of_actualConductor_zero hC) (goodDivisionFibers_of_reductionLaw hR)
    (localInertiaCriterion_of_restriction hI) hc hδ hγ hγ' hcentral

/-- The denominator count requires only the unweighted central count.
In particular neither the local Selmer bound nor any nontrivial Selmer
count is needed for the unweighted matching law. -/
theorem actualDenominator_of_central (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    {γ c δ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hcentral : CountEstimate
      (fun X => ((centralSample ((actualConductorData hC).family negative) h correctedHeight X (X^(1+γ))).card : ℝ))
      c δ 1) :
    ∃ δ' : ℝ, 0 < δ' ∧ CountEstimate
      (fun X => ((sample ((actualConductorData hC).family negative) h X).card : ℝ)) c δ' 1 := by
  let W := actualConductorData hC
  let F := W.family negative
  let ε := γ/48
  have he : 0 < ε := by positivity
  have hS1 (E : IsoClass K) : selmerSize F 1 E = 1 := selmerPointFamily_one _ _ E
  have hb (E : IsoClass K) : selmerSize F 1 E ≤ 1 * (F.norm E : ℝ)^ε := by
    rw [hS1,one_mul]
    exact Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt (W.candidateNorm_pos E)) he.le
  have hM : Summable (heightMoment F correctedHeight (1+ε)) :=
    actualHeightMoment hA hC negative (by linarith)
  have hAxis := axisSample_isBigO_of_summable F h (show 0 < 1/2+ε by linarith) W.candidateNorm_pos
    (W.axisMoment_summable negative powerSelmerFiniteness_proved (show 1/2 < 1/2+ε by linarith))
  have hcent : CountEstimate (fun X => ∑ E ∈ centralSample F h correctedHeight X (X^(1+γ)),
      selmerSize F 1 E) c δ 1 := by
    have heq : (fun X => ∑ E ∈ centralSample F h correctedHeight X (X^(1+γ)), selmerSize F 1 E) =
        fun X => ((centralSample F h correctedHeight X (X^(1+γ))).card : ℝ) := by
      funext X
      simp [hS1]
    rwa [heq]
  obtain ⟨hd,hδ'⟩ := full_count_of_central F h correctedHeight
    (fun E => zero_le_one.trans (correctedHeight_one_le E)) W.candidateNorm_pos he.le
    (by norm_num : 0 ≤ (1:ℝ)) hγ (show ε < γ/24 by dsimp [ε]; linarith) hγ' hδ 1 hb hM hAxis hcent
  have heq : selmerSum F h 1 = fun X => ((sample F h X).card : ℝ) := by
    funext X
    change ∑ E ∈ sample F h X, selmerSize F 1 E = _
    simp [hS1]
  rw [heq] at hd
  exact ⟨_,hδ',hd⟩

theorem actualAxisMass_tendsto_zero (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative)) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hd : CountEstimate (fun X => ((sample ((actualConductorData hC).family negative) h X).card : ℝ)) c δ 1) :
    Tendsto (weightAverage ((actualConductorData hC).family negative) h
      (fun _ E => ind (regularClass E = false))) atTop (𝓝 0) := by
  let W := actualConductorData hC
  let F := W.family negative
  have hAxis := axisSample_isBigO_of_summable F h (by norm_num : 0 < (2/3:ℝ)) W.candidateNorm_pos
    (W.axisMoment_summable negative powerSelmerFiniteness_proved (by norm_num : 1/2 < (2/3:ℝ)))
  have hpow : (fun X : ℝ => X^(2/3:ℝ)) =o[atTop] (fun X : ℝ => X^(5/6:ℝ)) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX hz
      exact ((Real.rpow_pos_of_pos hX _).ne' hz).elim
    · refine (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/6:ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
      rw [← Real.rpow_sub hX]
      norm_num
  have hsmall := (hAxis.trans_isLittleO hpow).const_mul_right hc.ne'
  have he := hsmall.trans_isBigO (denominator_equiv hc hδ hd).isBigO_symm
  have ht := he.tendsto_div_nhds_zero
  refine ht.congr' (Eventually.of_forall fun X => ?_)
  change ((axisSample F h X).card : ℝ) / (sample F h X).card =
    weightAverage F h (fun _ E => ind (regularClass E = false)) X
  unfold weightAverage mean axisSample
  simp only [ind]
  have hsum := Finset.sum_filter (s := sample F h X) (p := fun E => regularClass E = false) (f := fun _ => (1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  congr 1
  calc
    _ = _ := hsum
    _ = _ := Finset.sum_congr rfl fun E _ => by split <;> simp_all

end SelmerRank
