import SelmerRank.HigherSignedComparison
import SelmerRank.QuarticCellVolumeBounds
import SelmerRank.QuarticArithmeticTorsion

/-! The pair and Selmer sums on the same dyadic shell, before the
class multiplicity. The exact-order index removes rational torsion
only from the Selmer sum. -/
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

def pairs := exactRawSample hC (chosenContent c) X (2*Z) \ exactRawSample hC (chosenContent c) X Z

def pairSum := ∑ p ∈ pairs hC c X Z, U X (pairClass p)

def selected := (pairs hC c X Z).filter fun p =>
  ¬ rationalTorsionException m (pairClass p) ∧ U X (pairClass p) = 1

abbrev ExactIndex := Σ p : ↥(selected hC m U c X Z),
  {a : SelmerClasses (shortCurve (pairClass p.val).out) m // addOrderOf a = m}

theorem pairSum_eq (hZ : 0 ≤ Z) :
    pairSum hC U c X Z =
      (∑ p ∈ exactRawSample hC (chosenContent c) X (2*Z), U X (pairClass p)) -
      ∑ p ∈ exactRawSample hC (chosenContent c) X Z, U X (pairClass p) :=
  Finset.sum_sdiff_eq_sub (exactRawSample_mono_height hC _ X (by linarith))

theorem raw_eq (hZ : 0 ≤ Z) :
    Centered.rawDifference hC m m U X Z =
      (∑ c, contentShell hC m U c X Z) - (m:ℝ) * ∑ c, pairSum hC U c X Z := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  unfold Centered.rawDifference
  rw [Subsingleton.elim (Fintype.ofFinite (ClassGroup (𝓞 K)))
    (inferInstance : Fintype (ClassGroup (𝓞 K)))]
  apply Finset.sum_congr rfl
  intro c _
  rw [pairSum_eq hC U c X Z hZ]
  unfold contentShell
  simp only [Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]
  ring

theorem content_card (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) m))
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1) (hZ : 0 ≤ Z) :
    contentShell hC m U c X Z = (Nat.card (ExactIndex hC m U c X Z):ℝ) := by
  let : ∀ p : ↥(selected hC m U c X Z), Finite (SelmerClasses (shortCurve (pairClass p.val).out) m) :=
    fun p => hfin _
  let : ∀ p : ↥(selected hC m U c X Z), Fintype
      {a : SelmerClasses (shortCurve (pairClass p.val).out) m // addOrderOf a = m} :=
    fun _ => Fintype.ofFinite _
  unfold contentShell
  dsimp only
  rw [← Finset.sum_sdiff_eq_sub (exactRawSample_mono_height hC _ X (by linarith))]
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  simp_rw [←Nat.card_eq_fintype_card]
  change (∑ p ∈ pairs hC c X Z, exactWeight m U X (pairClass p)) =
    ∑ p : ↥(selected hC m U c X Z), classExactOrderCount m (pairClass p.val)
  rw [←Finset.attach_eq_univ,Finset.sum_attach _ (fun p => classExactOrderCount m (pairClass p)),
    selected,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rcases hU X (pairClass p) with h|h <;> by_cases ht : rationalTorsionException m (pairClass p) <;>
    simp [exactWeight,h,ht]

def PairEstimate (V : ℝ → ℝ → ℝ) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 0 < Z → |V X Z| ≤ B * Z^(5/6:ℝ)) ∧
  ∀ c, UniformShellSaving (fun X Z => pairSum hC U c X Z - V X Z)

theorem unit_estimate (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    PairEstimate hC (fun _ _ => 1) (rawShellVolume hC) := by
  obtain ⟨B,hB,h⟩ := rawShellVolume_abs_le hC hS
  refine ⟨⟨B,hB,fun X Z _ hZ => h X Z hZ⟩,fun c => ?_⟩
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,hs⟩ := rawShellVolume_sample_saving hBW hA hC hS hP (chosenContent c)
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,fun X Z hX hZ => ?_⟩
  dsimp only
  rw [pairSum_eq _ _ _ _ _ (by linarith)]
  simpa using hs X Z hX hZ

theorem cell_estimate (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K) :
    PairEstimate hC (fun X E => ind (actualCellInside R H Γ i X E)) (cellShellVolume R H Γ i) := by
  refine ⟨cellShellVolume_abs_le R H Γ i hR,fun c => ?_⟩
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,hs⟩ := rawCellSample_shell_saving R H Γ i hR hBW hA (chosenContent c)
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,fun X Z hX hZ => ?_⟩
  dsimp only
  rw [pairSum_eq _ _ _ _ _ (by linarith)]
  exact hs X Z hX hZ

end SelmerRank.HigherSiegel
