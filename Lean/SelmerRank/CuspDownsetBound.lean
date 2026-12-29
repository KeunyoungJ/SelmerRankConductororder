import SelmerRank.CuspIntegration

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace SelmerRank

theorem logWeight_mono {r scale : ℕ} (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k)
    {a b : List ℤ} (ha : a.length = r) (hb : b.length = r) (hle : weightLe a b = true) :
    logWeight r scale x a ≤ logWeight r scale x b := by
  unfold logWeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro k hk
  have hka : k < a.length := by rw [ha]; exact Finset.mem_range.mp hk
  have hkb : k < b.length := by rw [hb]; exact Finset.mem_range.mp hk
  have hkl : k < (List.zipWith (fun x y => decide (x≤y)) a b).length := by
    rw [List.length_zipWith,ha,hb,min_self]
    exact Finset.mem_range.mp hk
  unfold weightLe at hle
  have hmem := List.getElem_mem (l:=List.zipWith (fun x y : ℤ => decide (x≤y)) a b) (n:=k) hkl
  have he := List.all_eq_true.mp hle _ hmem
  rw [List.getElem_zipWith] at he
  simp only [id_eq,decide_eq_true_eq] at he
  rw [List.getD_eq_getElem _ _ hka,List.getD_eq_getElem _ _ hkb]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (hx k hk)

def forcedZeroSet (D : CuspData) (r scale : ℕ) (x : ℕ → ℝ) (t c : ℝ) : Finset ℕ :=
  D.coords.filter fun i => t+logWeight r scale x (D.weights.getD i []) < c

theorem forcedZeroSet_downClosed {D : CuspData} {r scale : ℕ}
    (hD : D.TorusCompatible r scale) (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k)
    (t c : ℝ) : D.DownClosed (forcedZeroSet D r scale x t c) := by
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro i hi j hj
  obtain ⟨hi,hiz⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
  have hh := logWeight_mono (scale:=scale) x hx (hD.1 j hj) (hD.1 i hi) hij
  exact Finset.mem_filter.mpr ⟨hj,by linarith⟩

/-- The analytic cusp bound follows for each of the three actual
weight systems provided that the forced zero set avoids the
representation's forbidden geometric patterns. -/
theorem cuspForcedZero_bound_of_assignment {D : CuspData} {r scale : ℕ}
    (hr : 0 < r) (hscale : 0 < scale) (hD : D.TorusCompatible r scale)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k)
    (k : ℕ) (hk : k ∈ Finset.range r) (hmax : ∀ l ∈ Finset.range r, x l ≤ x k)
    (t c : ℝ) (hc : c ≤ 0)
    (hne : (forcedZeroSet D r scale x t c).Nonempty)
    (hgood : ∀ b ∈ D.forbidden, ¬ b ⊆ forcedZeroSet D r scale x t c) :
    Real.exp ((∑ i ∈ D.coords \ forcedZeroSet D r scale x t c,
        (t+logWeight r scale x (D.weights.getD i []))) -
      (∑ j ∈ Finset.range D.roots.length, logWeight r scale x (D.roots.getD j []))) ≤
      Real.exp ((D.coords.card:ℝ)*(t-c)-t/10-(∑ l ∈ Finset.range r, x l)/(2*(r:ℝ))) := by
  let U := forcedZeroSet D r scale x t c
  apply cuspForcedZero_log_saving hr hscale hD x hx k hk hmax t c hc U (Finset.filter_subset _ _) hne
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi
    obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
    exact le_of_not_gt (fun he => hni (Finset.mem_filter.mpr ⟨hi,he⟩))
  · exact assign U (forcedZeroSet_downClosed hD x hx t c) hgood

end SelmerRank
