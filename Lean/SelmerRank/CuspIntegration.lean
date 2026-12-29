import SelmerRank.CuspTorus
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators

namespace SelmerRank

theorem cuspProductIntegral (r : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ s : Fin r → ℝ, ∏ i, (s i)^(-1-a)
      ∂(Measure.pi fun _ : Fin r => volume.restrict (Ioi (1:ℝ)))) = (1/a)^r := by
  rw [integral_fintype_prod_eq_pow (ι:=Fin r) (μ:=volume.restrict (Ioi (1:ℝ))) (fun x : ℝ => x^(-1-a))]
  simp [cuspIntegral_oneDimensional a 1 ha zero_lt_one]

theorem cuspProduct_integrable (r : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun s : Fin r → ℝ => ∏ i, (s i)^(-1-a))
      (Measure.pi fun _ : Fin r => volume.restrict (Ioi (1:ℝ))) := by
  apply Integrable.fintype_prod (f:=fun (_ : Fin r) (x : ℝ) => x^(-1-a))
  intro i
  exact integrableOn_Ioi_rpow_of_lt (by linarith : -1-a < -1) zero_lt_one

/-- A single coordinate tail of the untruncated weight density. -/
theorem cuspProductIntegral_tail (r : ℕ) (j : Fin r) (a M : ℝ) (ha : 0 < a) (hM : 1 ≤ M) :
    (∫ s : Fin r → ℝ, indicator {s : Fin r → ℝ | M < s j} (fun s => ∏ i, (s i)^(-1-a)) s
       ∂(Measure.pi fun _ : Fin r => volume.restrict (Ioi (1:ℝ)))) =
      M^(-a)/a*(1/a)^(r-1) := by
  let f := fun i : Fin r => fun x : ℝ => if i=j then (Ioi M).indicator (fun x => x^(-1-a)) x else x^(-1-a)
  have he : (fun s : Fin r → ℝ => indicator {s : Fin r → ℝ | M < s j} (fun s => ∏ i, (s i)^(-1-a)) s) =
      fun s => ∏ i, f i (s i) := by
    funext s
    by_cases h : M < s j
    · rw [indicator_of_mem (show s ∈ {s : Fin r → ℝ | M < s j} from h)]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i=j
      · subst i; simp [f,show s j ∈ Ioi M from h]
      · simp [f,hi]
    · rw [indicator_of_notMem (show s ∉ {s : Fin r → ℝ | M < s j} from h)]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [f,show s j ∉ Ioi M from h]
  rw [he,integral_fintype_prod_eq_prod,← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
  have h₁ : ∫ x, f j x ∂volume.restrict (Ioi (1:ℝ)) = M^(-a)/a := by
    simp only [f,ite_true]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      show Ioi M ∩ Ioi (1:ℝ) = Ioi M by exact inter_eq_left.mpr (Ioi_subset_Ioi hM)]
    exact cuspIntegral_oneDimensional a M ha (zero_lt_one.trans_le hM)
  have h₂ : ∀ i ∈ Finset.univ.erase j, ∫ x, f i x ∂volume.restrict (Ioi (1:ℝ)) = 1/a := by
    intro i hi
    simp only [f,ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [cuspIntegral_oneDimensional a 1 ha zero_lt_one,Real.one_rpow]
  rw [h₁,Finset.prod_congr rfl h₂,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin,mul_comm]

theorem cuspForcedZero_log_saving {D : CuspData} {r scale : ℕ}
    (hr : 0 < r) (hscale : 0 < scale) (hD : D.TorusCompatible r scale)
    (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k)
    (k : ℕ) (hk : k ∈ Finset.range r) (hmax : ∀ l ∈ Finset.range r, x l ≤ x k)
    (t c : ℝ) (hc : c ≤ 0) (U : Finset ℕ)
    (hU : U ⊆ D.coords) (hne : U.Nonempty)
    (hz : ∀ i ∈ U, t+logWeight r scale x (D.weights.getD i []) < c)
    (hn : ∀ i ∈ D.coords \ U, c ≤ t+logWeight r scale x (D.weights.getD i []))
    (ha : ∀ j ∈ D.simple, ∃ f, D.Assignment U j f) :
    Real.exp ((∑ i ∈ D.coords \ U, (t+logWeight r scale x (D.weights.getD i []))) -
      (∑ j ∈ Finset.range D.roots.length, logWeight r scale x (D.roots.getD j []))) ≤
      Real.exp ((D.coords.card:ℝ)*(t-c)-t/10-(∑ l ∈ Finset.range r, x l)/(2*(r:ℝ))) := by
  obtain ⟨j,hj,hj',hroot⟩ := CuspData.logRoot_simple hD hscale x k hk
  obtain ⟨f,hf⟩ := ha j hj
  obtain ⟨i,hi⟩ := hne
  have h₁ := cuspLogProduct_bound hD x hx U hU j hj' f hf t c hc hn
  rw [hroot] at h₁
  have h₂ := CuspData.logWeight_lower hD hscale x hx (x k) (hx k hk) hmax i (hU hi)
  have h₃ : t < 5*x k+c := by linarith [hz i hi]
  have h₄ := cuspLogSaving hr x (x k) t c (hx k hk) hmax h₃ hc
  apply Real.exp_le_exp.mpr
  linarith

end SelmerRank
