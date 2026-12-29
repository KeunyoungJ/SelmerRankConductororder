import SelmerRank.HigherWindowCompare
import SelmerRank.HigherWindowDomain

/-! Transfer the cusp estimate to the complement of a compact body
in a fundamental domain covered by finitely many translates. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Matrix Set MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint (WeilPGL2Input)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
variable {K : Type} [Field K] [NumberField K] {d r : ℕ} {I : Type} [Fintype I]
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, SecondCountableTopology (G v)]
  {T : (Fin r → ℕ) → Arch G}

def ClearedTranslate (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion) (D : CuspData)
    (P : (Fin d → K) → Prop) (δ : Arch G) : Prop :=
  ∃ R : (Fin d → K) → Fin d → K, Function.Injective R ∧
    (∀ x, embed (R x) = action L δ⁻¹ (embed x)) ∧
    ∃ a : K, a ≠ 0 ∧ ∀ x, P x → Good D (R x) ∧
      ∀ i, a*R x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K)

theorem translated_tail (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hm : ∀ v g h, L v (g*h) = L v g * L v h)
    (D : CuspData) (P : (Fin d → K) → Prop) (W : Set (Arch G)) (H : ℝ) (hH : 0 < H)
    (B : BandData (Arch G) T) (s : ℕ) (e : ℝ) (δ : I → Arch G)
    (hδ : ∀ i, ClearedTranslate L D P (δ i)) (μ : Measure (Arch G)) [μ.IsHaarMeasure]
    (ht : ∀ H' : ℝ, 0 < H' → ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
      (∫⁻ g in deep B s (Real.log Z/e) ε, count L D W H' (Real.log Z/e) g ∂μ) ≤
        ENNReal.ofReal (C * Z^(((d:ℝ)-ε)/e))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F ⊆ cover B δ, ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
      (∫⁻ g in F \ core B δ (spacing K s) (ε*(Real.log Z/e)),
        tally L P W H (Real.log Z/e) g ∂μ) ≤ ENNReal.ofReal (C * Z^(((d:ℝ)-ε)/e)) := by
  have h (i : I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
      (∫⁻ g in deep B s (Real.log Z/e) ε, tally L P W H (Real.log Z/e) (δ i * g) ∂μ) ≤
        ENNReal.ofReal (C * Z^(((d:ℝ)-ε)/e)) := by
    obtain ⟨R,hi,hR,a,ha,hP⟩ := hδ i
    obtain ⟨H',hH',hB⟩ := tally_bound L hm D P W H hH (δ i) R hi hR a ha hP
    obtain ⟨C,hC,hC'⟩ := ht H' hH'
    exact ⟨C,hC,fun Z ε hZ he => (lintegral_mono (hB _)).trans (hC' Z ε hZ he)⟩
  choose C hC hg using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun F hF Z ε hZ he => ?_⟩
  refine (complement_integral B δ μ _ _ F hF _).trans ?_
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (hC i) (Real.rpow_nonneg (zero_le_one.trans hZ) _))]
  exact Finset.sum_le_sum fun i _ => hg i Z ε hZ he

end SelmerRank.HigherSiegel
