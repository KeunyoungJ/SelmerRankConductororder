import SelmerRank.HigherBodyShell

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open ContentShell QuarticComparison
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ)

theorem signed_tail_transfer
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) m))
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hm : 1 ≤ m) (hm' : m ≤ 5) (hb : 0 < b) (hb' : b ≤ 1)
    (c : ClassGroup (𝓞 K)) :
    UniformShellSaving (fun X Z => contentShell hC m U c X Z -
      (Nat.card (Retained hC m U c (T c) b X Z):ℝ)) := by
  obtain ⟨a,D,Y,ha,ha',hD,hY,he⟩ := omitted_index hC m U c (T c) b hA (hS c)
    hred hI C hf hm hm' hb hb'
  refine ⟨a,D,Y,ha,ha',hD,hY,fun X Z hx hz => ?_⟩
  dsimp only
  rw [partition hC m U c (T c) b hfin hU X Z (by linarith),add_sub_cancel_left,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  exact he X Z hx hz

theorem signed_raw_transfer (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (A : ClassGroup (𝓞 K) → ℝ → ℝ → ℝ) (α V a D : ℝ) (hV : α*V = m)
    (ha : 0 < a) (ha' : a < 5/6) (hD : 0 ≤ D)
    (R : ℝ → ℝ) (hR : ∀ M w Z : ℝ, 0 < Z → |w| ≤ M*Z^(5/6:ℝ) →
      |V*w - R Z*w| ≤ M*D*Z^a)
    (ht : ∀ c, UniformShellSaving (fun X Z => contentShell hC m U c X Z - A c X Z))
    (hb : ∀ c, UniformShellSaving (fun X Z => A c X Z - α*R Z*L X Z)) :
    UniformShellSaving (Centered.rawDifference hC m m U) := by
  obtain ⟨M,hM,hl⟩ := hL.1
  have hv : UniformShellSaving (fun X Z => (m:ℝ)*L X Z - α*R Z*L X Z) := by
    refine ⟨a,|α| * (M*D),2,ha,ha',by positivity,le_rfl,fun X Z hx hz => ?_⟩
    have hz' : 0 < Z := by linarith
    dsimp only
    rw [←hV,mul_assoc,mul_assoc,←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR _ _ _ hz' (hl X Z hx hz')) (abs_nonneg _)
  have h (c : ClassGroup (𝓞 K)) : UniformShellSaving
      (fun X Z => contentShell hC m U c X Z - (m:ℝ)*pairSum hC U c X Z) := by
    convert (((ht c).add (hb c)).sub hv).sub ((hL.2 c).mul (m:ℝ)) using 1
    funext X Z
    ring
  obtain ⟨e,B,Y,he,he',hB,hY,h'⟩ := UniformShellSaving.sum Finset.univ _ h
  refine ⟨e,B,Y,he,he',hB,hY,fun X Z hx hz => ?_⟩
  rw [raw_eq hC m U X Z (by linarith),Finset.mul_sum,←Finset.sum_sub_distrib]
  exact h' X Z hx hz

end SelmerRank.HigherSiegel
