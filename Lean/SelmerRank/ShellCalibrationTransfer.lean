import SelmerRank.HeightAxisCalibration
import SelmerRank.IncrementCells

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def HeightMeanAt (F : Family K) (h : FiniteCutoffs F) (j : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun Y => heightSum F h ((496:ℝ)^Module.finrank ℚ K) Y (selmerSize F j) /
    (heightSample F h ((496:ℝ)^Module.finrank ℚ K) Y).card) atTop (𝓝 a)

def HeightIncrementLimit (F : Family K) (h : FiniteCutoffs F) (m : ℕ) : Prop :=
  Tendsto (fun Y => heightSum F h ((496:ℝ)^Module.finrank ℚ K) Y (selmerIncrement F m) /
    (heightSample F h ((496:ℝ)^Module.finrank ℚ K) Y).card) atTop (𝓝 (m:ℝ))

theorem HeightIncrementLimit.of_prime_mean {F : Family K} {h : FiniteCutoffs F}
    {m : ℕ} (hm : m ≠ 4)
    (hne : ∀ᶠ Y in atTop, (heightSample F h ((496:ℝ)^Module.finrank ℚ K) Y).Nonempty)
    (ht : HeightMeanAt F h m ((m:ℝ)+1)) : HeightIncrementLimit F h m := by
  have ht' : Tendsto (fun Y => heightSum F h ((496:ℝ)^Module.finrank ℚ K) Y (selmerSize F m) /
    (heightSample F h ((496:ℝ)^Module.finrank ℚ K) Y).card) atTop (𝓝 ((m:ℝ)+1)) := ht
  have hh := ht'.sub (tendsto_const_nhds (x:=1))
  rw [add_sub_cancel_right] at hh
  apply hh.congr'
  filter_upwards [hne] with Y hY
  have hcard : ((heightSample F h ((496:ℝ)^Module.finrank ℚ K) Y).card:ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hY)
  simp [heightSum,selmerIncrement,hm,Finset.sum_sub_distrib,sub_div,hcard]

theorem HeightIncrementLimit.of_four_mean {F : Family K} {h : FiniteCutoffs F}
    (h₂ : HeightMeanAt F h 2 3) (h₄ : HeightMeanAt F h 4 7) :
    HeightIncrementLimit F h 4 := by
  have hh := h₄.sub h₂
  norm_num at hh ⊢
  apply hh.congr
  intro Y
  simp [heightSum,selmerIncrement,Finset.sum_sub_distrib,sub_div]

/-- These estimates use one pair volume for the unweighted and increment
orbit counts, with the constant ratio r fixed independently of the test. -/
def CommonShellCount (F : Family K) (h : FiniteCutoffs F) (m : ℕ) (r : ℝ)
    (U : ℝ → IsoClass K → ℝ) : Prop :=
  ∃ (b C₀ C₁ : ℝ) (V : ℝ → ℝ → ℝ), 0 < b ∧ b < 5/6 ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    (∀ X Z : ℝ, 0 < X → 2 ≤ Z → |shellSum F h U X Z-V X Z| ≤ C₀*Z^b) ∧
    (∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum F h (fun X E => U X E*selmerIncrement F m E) X Z-r*V X Z| ≤ C₁*Z^b)

theorem CommonShellCount.saving (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} {r : ℝ} {U : ℝ → IsoClass K → ℝ} (hU : ∀ X E, |U X E| ≤ 1)
    (hs : CommonShellCount ((actualConductorData hC).family negative) h m r U) :
    ShellSaving ((actualConductorData hC).family negative) h
      (testedIncrement ((actualConductorData hC).family negative) m r U) := by
  obtain ⟨b,C₀,C₁,V,hb,hb',hc0,hc1,hp,ho⟩ := hs
  exact shellComparison_of_two_counts _ h m r b C₀ C₁ hb hb' hc0 hc1
    ((496:ℝ)^Module.finrank ℚ K) (by positivity) (conductor_le_height hC) U hU V hp ho

variable (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)

local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs hA hC negative

include hBW hA hS hP hR hI hG hf in
theorem CommonShellCount.calibrate {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    {r : ℝ} (hs : CommonShellCount F₀ h₀ m r (fun _ _ => 1))
    (ht : HeightIncrementLimit F₀ h₀ m) :
    r = m :=
  actualHeight_calibration_of_shell hBW hA hC hS hP hR hI hG C hf negative h₀ hm hm' r
    (hs.saving hC negative h₀ (fun _ _ => by norm_num)) ht

include hBW hA hS hP hR hI hG hf in
theorem actualMeanGoal_of_common_shells
    (hr : ℕ → ℝ)
    (hs : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → CommonShellCount F₀ h₀ m (hr m) (fun _ _ => 1))
    (ht : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → HeightIncrementLimit F₀ h₀ m) : MeanGoal F₀ := by
  apply actualMeanGoal_of_shells hBW hA hC hS hP hR hI hG C hf negative
  intro m hm hm'
  have hh := hs m hm hm'
  have he := hh.calibrate hBW hA hC hS hP hR hI hG C hf negative hm hm' (ht m hm hm')
  rw [he] at hh
  exact hh.saving hC negative h₀ (fun _ _ => by norm_num)

theorem cellComparison_of_common_shells (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (h : FiniteCutoffs (rootFamily R)) {m : ℕ} {r : ℝ} (hr : r = m)
    (hs : ∀ Γ (i : CellIndex H Γ), CommonShellCount (rootFamily R) h m r
      (fun X E => ind (actualCellInside R H Γ i X E))) :
    CellComparison R H h m := by
  intro Γ i
  have hh := hs Γ i
  rw [hr] at hh
  exact hh.saving hC (rootNegative R) h (fun X E => by
    by_cases he : actualCellInside R H Γ i X E <;> simp [ind,he])

end SelmerRank
