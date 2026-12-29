import SelmerRank.CuspIntegration

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators Topology

namespace SelmerRank

theorem CuspData.logRootSum_lower {D : CuspData} {r scale : ℕ} (hD : D.TorusCompatible r scale)
    (hs : 0 < scale) (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k) :
    (∑ k ∈ Finset.range r, x k) ≤
      ∑ j ∈ Finset.range D.roots.length, logWeight r scale x (D.roots.getD j []) := by
  have hsc : (0:ℝ) < scale := by exact_mod_cast hs
  unfold logWeight
  rw [← Finset.sum_div,Finset.sum_comm]
  apply (le_div_iff₀ hsc).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨j,_,hj,he⟩ := hD.2.2.2.2.1 k hk
  have hz : (D.roots.getD j []).getD k 0 = (scale:ℤ) := by rw [he k hk]; simp
  have hroot : ((D.roots.getD j []).getD k 0:ℝ)=scale := by exact_mod_cast hz
  have hn : (0:ℝ) ≤ x k := hx k hk
  calc
    _ = ((D.roots.getD j []).getD k 0:ℝ)*x k := by rw [hroot,mul_comm]
    _ ≤ ∑ j ∈ Finset.range D.roots.length, ((D.roots.getD j []).getD k 0:ℝ)*x k :=
      Finset.single_le_sum (f:=fun i => ((D.roots.getD i []).getD k 0:ℝ)*x k)
        (fun i hi => mul_nonneg (by exact_mod_cast hD.2.2.2.1 i hi k hk) hn) hj

theorem cuspLogNoZero_bound {D : CuspData} {r scale : ℕ} (hD : D.TorusCompatible r scale)
    (hs : 0 < scale) (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k) (t : ℝ) :
    (∑ i ∈ D.coords, (t+logWeight r scale x (D.weights.getD i []))) -
      ∑ j ∈ Finset.range D.roots.length, logWeight r scale x (D.roots.getD j []) ≤
      (D.coords.card:ℝ)*t-∑ k ∈ Finset.range r, x k := by
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,CuspData.logWeight_sum hD,add_zero]
  exact sub_le_sub_left (CuspData.logRootSum_lower hD hs x hx) _

def cuspTorusMeasure (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi fun _ : Fin r => volume.restrict (Ioi (1:ℝ))

def cuspTorusDensity (r : ℕ) (a : ℝ) (s : Fin r → ℝ) : ℝ :=
  ∏ i, (s i)^(-1-a)

theorem cuspTorusMeasure_ae (r : ℕ) :
    ∀ᵐ s ∂cuspTorusMeasure r, ∀ i, 1 < s i := by
  unfold cuspTorusMeasure
  apply eventually_all.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (i:=i)).eventually (ae_restrict_mem measurableSet_Ioi)

theorem cuspTorusDensity_nonneg (r : ℕ) (a : ℝ) :
    0 ≤ᵐ[cuspTorusMeasure r] cuspTorusDensity r a := by
  filter_upwards [cuspTorusMeasure_ae r] with s hs
  exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (zero_le_one.trans (hs i).le) _)

theorem cuspTorusDensity_integrable (r : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (cuspTorusDensity r a) (cuspTorusMeasure r) :=
  cuspProduct_integrable r a ha

def cuspTorusTail (r : ℕ) (M : ℝ) : Set (Fin r → ℝ) :=
  {s | ∃ i, M < s i}

theorem cuspTorusTail_measurable (r : ℕ) (M : ℝ) : MeasurableSet (cuspTorusTail r M) := by
  have he : cuspTorusTail r M = ⋃ i : Fin r, {s | M < s i} := by ext s; simp [cuspTorusTail]
  rw [he]
  exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))

/-- The tail where any simple-root parameter exceeds M is bounded by
the sum of its coordinate tails. -/
theorem cuspTorusTail_integral (r : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 1 ≤ M) :
    (∫ s, (cuspTorusTail r M).indicator (cuspTorusDensity r a) s ∂cuspTorusMeasure r) ≤
      (r:ℝ)*(M^(-a)/a*(1/a)^(r-1)) := by
  let f := fun i : Fin r => ({s : Fin r → ℝ | M < s i}).indicator (cuspTorusDensity r a)
  have hF (i : Fin r) : Integrable (f i) (cuspTorusMeasure r) :=
    (cuspTorusDensity_integrable r a ha).indicator (measurableSet_lt measurable_const (measurable_pi_apply i))
  have hle : (cuspTorusTail r M).indicator (cuspTorusDensity r a) ≤ᵐ[cuspTorusMeasure r]
      fun s => ∑ i, f i s := by
    filter_upwards [cuspTorusDensity_nonneg r a] with s hs
    have hn : ∀ i : Fin r, 0 ≤ f i s := fun i => by
      unfold f
      exact indicator_nonneg (fun _ _ => hs) s
    by_cases h : s ∈ cuspTorusTail r M
    · obtain ⟨i,hi⟩ := h
      rw [indicator_of_mem (show s ∈ cuspTorusTail r M from ⟨i,hi⟩)]
      have he : f i s = cuspTorusDensity r a s := indicator_of_mem hi _
      rw [← he]
      exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    · rw [indicator_of_notMem h]
      exact Finset.sum_nonneg (fun i _ => hn i)
  have hh := integral_mono_ae ((cuspTorusDensity_integrable r a ha).indicator (cuspTorusTail_measurable r M))
    (integrable_finsetSum Finset.univ (fun i _ => hF i)) hle
  rw [integral_finsetSum _ (fun i _ => hF i)] at hh
  refine hh.trans_eq ?_
  have hfi (i : Fin r) : ∫ s, f i s ∂cuspTorusMeasure r = M^(-a)/a*(1/a)^(r-1) :=
    cuspProductIntegral_tail r i a M ha hM
  simp only [hfi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end SelmerRank
