import SelmerRank.HigherRawShell
import SelmerRank.HigherRecordPairTail
import SelmerRank.HigherBodyShell
import SelmerRank.HigherSeriesVolume
import SelmerRank.HigherSeriesRecords

/-! One-sided shell estimates with a marked series hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open ContentShell QuarticComparison QuarticDescent
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (X Z : ℝ)

theorem unit_estimate_series (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    PairEstimate hC (fun _ _ => 1) (rawShellVolume hC) := by
  obtain ⟨B,hB,h⟩ := rawShellVolume_abs_le hC hS
  refine ⟨⟨B,hB,fun X Z _ hZ => h X Z hZ⟩,fun c => ?_⟩
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,hs⟩ := rawShellVolume_sample_saving_series hBW hA hC hS hP (chosenContent c)
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,fun X Z hX hZ => ?_⟩
  dsimp only
  rw [pairSum_eq _ _ _ _ _ (by linarith)]
  simpa using hs X Z hX hZ

theorem cell_estimate_series (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K) :
    PairEstimate hC (fun X E => ind (actualCellInside R H Γ i X E)) (cellShellVolume R H Γ i) := by
  refine ⟨cellShellVolume_abs_le R H Γ i hR,fun c => ?_⟩
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,hs⟩ := rawCellSample_shell_saving_series R H Γ i hR hBW hA (chosenContent c)
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,fun X Z hX hZ => ?_⟩
  dsimp only
  rw [pairSum_eq _ _ _ _ _ (by linarith)]
  exact hs X Z hX hZ

end SelmerRank.HigherSiegel

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (m : ℕ) (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K))
    (S : Finset (FinitePrime K)) (b : ℝ)

theorem omitted_count_series (hA : MarkedSeriesConvergence K)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z : ℝ, 1 ≤ Z →
      ((omitted hC m U c S b X Z).card:ℝ) ≤ C*(2*Z)^(5/6-b/104) := by
  obtain ⟨C,hC₀,h⟩ := rawRecordNorm_powerSaving_series hA hC (chosenContent c) S hS (b/2) (by positivity)
  refine ⟨C,hC₀,fun X Z hZ => ?_⟩
  have he := h (2*Z) (by linarith)
  rw [show 5/6-b/2/52 = 5/6-b/104 by ring] at he
  apply le_trans _ he
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hp
  have hm := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,hp⟩

theorem omitted_index_series (hA : MarkedSeriesConvergence K)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hm : 1 ≤ m) (hm' : m ≤ 5) (hb : 0 < b) (hb' : b ≤ 1) :
    UpperError (fun X Z => ∑ p ∈ omitted hC m U c S b X Z, classExactOrderCount m (pairClass p)) := by
  exact omitted_index_of_count hC m U c S b
    (omitted_count_series hC m U c S b hA hS hb) hred hI C hf hm hm' hb hb'

end SelmerRank.HigherSiegel

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open ContentShell QuarticComparison
variable {K : Type} [Field K] [NumberField K]

variable (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ)

theorem tail_transfer_series
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) m))
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (A : ℝ → ℝ → ℝ) (hA : MarkedSeriesConvergence K)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hm : 1 ≤ m) (hm' : m ≤ 5) (hb : 0 < b) (hb' : b ≤ 1)
    (ht : UpperError (fun X Z => (Nat.card (Retained hC m U c S b X Z):ℝ) - A X Z)) :
    UpperError (fun X Z => contentShell hC m U c X Z - A X Z) := by
  obtain ⟨a,D,T,ha,ha',hD,hT,h⟩ := ht.add
    (omitted_index_series hC m U c S b hA hS hred hI C hf hm hm' hb hb')
  refine ⟨a,D,T,ha,ha',hD,hT,fun X Z hx hz => ?_⟩
  dsimp only
  rw [partition hC m U c S b hfin hU X Z (by linarith),add_sub_right_comm]
  exact h X Z hx hz

end SelmerRank.HigherSiegel
