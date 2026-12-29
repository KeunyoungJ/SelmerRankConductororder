import SelmerRank.ActualMean
import SelmerRank.TwistCells

/-! H, lem:central. The denominator, the three prime increments and
S₄-S₂ may be counted separately. No identification with exact order
four on the rational 2-torsion locus is made here. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

def centralMass (γ : ℝ) (u : IsoClass K → ℝ) (X : ℝ) : ℝ :=
  ∑ E ∈ centralSample F h correctedHeight X (X^(1+γ)), u E

def selmerIncrement (m : ℕ) (E : IsoClass K) : ℝ :=
  selmerSize F m E - (if m = 4 then selmerSize F 2 E else 1)

theorem CountEstimate.weaken {A : ℝ → ℝ} {c a δ δ' : ℝ} (hA : CountEstimate A c δ a)
    (hle : δ' ≤ δ) : CountEstimate A c δ' a :=
  hA.trans (power_isBigO (sub_le_sub_left hle _))

theorem centralMass_add {γ c δ a b : ℝ} {u v w : IsoClass K → ℝ}
    (hu : CountEstimate (centralMass F h γ u) c δ a)
    (hv : CountEstimate (centralMass F h γ v) c δ b)
    (he : ∀ E, u E + v E = w E) :
    CountEstimate (centralMass F h γ w) c δ (a+b) := by
  apply (hu.add hv).congr' _ EventuallyEq.rfl
  filter_upwards with X
  simp only [centralMass]
  rw [← show (fun E => u E + v E) = w from funext he,Finset.sum_add_distrib]
  ring

theorem central_of_increments {γ c δ : ℝ} (hS : ∀ E, selmerSize F 1 E = 1)
    (h₁ : CountEstimate (centralMass F h γ (fun _ => 1)) c δ 1)
    (hi : ∀ m : ℕ, 2 ≤ m → m ≤ 5 →
      CountEstimate (centralMass F h γ (selmerIncrement F m)) c δ m) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      CountEstimate (centralMass F h γ (selmerSize F m)) c δ (meanCoefficient m) := by
  have hp (m : ℕ) (h₂ : 2 ≤ m) (h₅ : m ≤ 5) (hne : m ≠ 4) :
      CountEstimate (centralMass F h γ (selmerSize F m)) c δ ((m:ℝ)+1) :=
    centralMass_add F h (hi m h₂ h₅) h₁ (fun E => by simp [selmerIncrement,hne])
  have h₂ : CountEstimate (centralMass F h γ (selmerSize F 2)) c δ 3 := by
    have h₂ := hp 2 (by decide) (by decide) (by decide)
    norm_num at h₂
    exact h₂
  intro m hm₁ hm₅
  interval_cases m
  · rw [show selmerSize F 1 = fun _ => 1 from funext hS]
    exact h₁
  · exact h₂
  · have h₃ := hp 3 (by decide) (by decide) (by decide)
    norm_num at h₃
    exact h₃
  · have h₄ : CountEstimate (centralMass F h γ (selmerSize F 4)) c δ ((4:ℕ)+ (3:ℝ)) :=
      centralMass_add F h (hi 4 (by decide) (by decide)) h₂ (fun E => by simp [selmerIncrement])
    norm_num [meanCoefficient] at h₄ ⊢
    exact h₄
  · have h₅ := hp 5 (by decide) (by decide) (by decide)
    norm_num at h₅
    exact h₅

theorem actualMeanGoal_of_increments (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool) {γ c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (h₁ : CountEstimate (centralMass ((actualConductorData hC).family negative) h γ
      (fun _ => 1)) c δ 1)
    (hi : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∃ d : ℝ, 0 < d ∧
      CountEstimate (centralMass ((actualConductorData hC).family negative) h γ
        (selmerIncrement ((actualConductorData hC).family negative) m)) c d m) :
    MeanGoal ((actualConductorData hC).family negative) := by
  obtain ⟨d₂,h₂,e₂⟩ := hi 2 (by decide) (by decide)
  obtain ⟨d₃,h₃,e₃⟩ := hi 3 (by decide) (by decide)
  obtain ⟨d₄,h₄,e₄⟩ := hi 4 (by decide) (by decide)
  obtain ⟨d₅,h₅,e₅⟩ := hi 5 (by decide) (by decide)
  let d := min δ (min d₂ (min d₃ (min d₄ d₅)))
  have hd : 0 < d := lt_min hδ (lt_min h₂ (lt_min h₃ (lt_min h₄ h₅)))
  apply actualMeanGoal_of_central hA hC hR hI hG C hf negative hc hd hγ hγ'
  intro _
  refine central_of_increments _ h (selmerPointFamily_one _ _) (h₁.weaken (min_le_left _ _)) ?_
  intro m hm₂ hm₅
  interval_cases m
  · exact e₂.weaken (by unfold d; grind)
  · exact e₃.weaken (by unfold d; grind)
  · exact e₄.weaken (by unfold d; grind)
  · exact e₅.weaken (by unfold d; grind)

/-- Fixed-cell subcounts need only qualitative convergence at scale
c X^(5/6), with no uniform rate or simultaneous cutoff. -/
theorem SampleCells.lowerCounts_of_subcounts {I : Type} (P : SampleCells K I)
    {u : IsoClass K → ℝ} {σ c : ℝ} (hc : 0 < c)
    (hd : (fun X => ((sample F h X).card : ℝ)) ~[atTop] (fun X => c * X^(5/6:ℝ)))
    (hs : ∀ i, ∃ A : ℝ → ℝ, Tendsto (fun X => A X / (c*X^(5/6:ℝ))) atTop (𝓝 (σ*P.mass i)) ∧
      ∀ᶠ X in atTop, A X ≤ ∑ E ∈ sample F h X, ind (P.inside i X E) * u E) :
    P.LowerCounts F h u σ := by
  have ht := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    exact (mul_pos hc (Real.rpow_pos_of_pos hX _)).ne')).mp hd
  intro i
  obtain ⟨A,hA,hb⟩ := hs i
  refine ⟨fun X => A X / (sample F h X).card,?_,
    hb.mono fun X hX => div_le_div_of_nonneg_right hX (by positivity)⟩
  have he := hA.div ht one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (mul_pos hc (Real.rpow_pos_of_pos hX _)).ne' _ _

theorem actualMatching_of_central_subcounts
    (hA : OpenAITheoremAForFixedExtension K)
    {hC : LocalConductorInput K} {R : LocalRootNumberInput hC} {H : HilbertInput K}
    {I : FiniteTwistGroup K → Type} (Q : ∀ G, TwistCells R H G (I G))
    (h : FiniteCutoffs (rootFamily R))
    {γ c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (h₁ : CountEstimate (centralMass (rootFamily R) h γ (fun _ => 1)) c δ 1)
    (hs : ∀ G i, ∃ A : ℝ → ℝ,
      Tendsto (fun X => A X / (c*X^(5/6:ℝ))) atTop (𝓝 ((Q G).mass i)) ∧
      ∀ᶠ X in atTop, A X ≤ ∑ E ∈ sample (rootFamily R) h X, ind ((Q G).inside i X E))
    (hp : ∃ G, ∃ i : I G, 0 < (Q G).mass i ∧
      (∃ d, (Q G).flags i d = (true,false)) ∧ (∃ d, (Q G).flags i d = (true,true))) :
    Tendsto (matched (rootFamily R) h) atTop (𝓝 (sSup (Set.range fun G => (Q G).κ))) ∧
      0 < sSup (Set.range fun G => (Q G).κ) := by
  have he : centralMass (rootFamily R) h γ (fun _ => 1) = fun X =>
      ((centralSample (rootFamily R) h correctedHeight X (X^(1+γ))).card : ℝ) := by
    funext X
    simp [centralMass]
  rw [he] at h₁
  obtain ⟨d,hd,hfull⟩ := actualDenominator_of_central hA hC (rootNegative R) hδ hγ hγ' h h₁
  have heq := denominator_equiv hc hd hfull
  have hne : Populated (rootFamily R) h := by
    have hpos := heq.eventually_pos ((eventually_gt_atTop (0:ℝ)).mono
      fun X hX => mul_pos hc (Real.rpow_pos_of_pos hX _))
    exact hpos.mono fun X hX => Finset.card_pos.mp (by exact_mod_cast hX)
  apply TwistCells.positive_limit Q hne
  · intro G
    apply SampleCells.lowerCounts_of_subcounts _ _ _ hc heq
    simpa only [one_mul,mul_one] using hs G
  · obtain ⟨G,i,hi,h₀,h₁⟩ := hp
    exact ⟨G,(Q G).positive hi h₀ h₁⟩

end SelmerRank
