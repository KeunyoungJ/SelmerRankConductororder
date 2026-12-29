import SelmerRank.CuspLatticeTail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Discrete simple-root sums. A large coordinate contributes its full
exponential saving after the geometric sum in that coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace SelmerRank.HigherSiegel
variable {r : ℕ}

def decay (z : ℝ) (b : Fin r → ℕ) : ℝ := Real.exp (-z * ∑ i, (b i:ℝ))

theorem decay_pos (z : ℝ) (b : Fin r → ℕ) : 0 < decay z b := Real.exp_pos _

theorem decay_prod (z : ℝ) (b : Fin r → ℕ) :
    decay z b = ∏ i, Real.exp (-z) ^ b i := by
  rw [decay,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Real.exp_nat_mul,mul_comm]

theorem geometric (z : ℝ) (hz : 0 < z) (S : Finset ℕ) :
    ∑ i ∈ S, Real.exp (-z) ^ i ≤ (1-Real.exp (-z))⁻¹ := by
  have hq : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have hp := (Real.exp_pos (-z)).le
  rw [←tsum_geometric_of_lt_one hp hq]
  exact (summable_geometric_of_lt_one hp hq).sum_le_tsum S (fun i _ => pow_nonneg hp _)

theorem geometric_tail (z : ℝ) (hz : 0 < z) (x : ℝ) (S : Finset ℕ) :
    ∑ i ∈ S, (if x < z*i then Real.exp (-z)^i else 0) ≤
      Real.exp (-x) * (1-Real.exp (-z))⁻¹ := by
  let T := S.filter (fun (i : ℕ) => x < z*i)
  rw [←Finset.sum_filter]
  change (∑ i ∈ T, Real.exp (-z)^i) ≤ _
  by_cases h : T.Nonempty
  · let k := T.min' h
    have hk : x < z*k := (Finset.mem_filter.mp (T.min'_mem h)).2
    have hl (i : ℕ) (hi : i ∈ T) : k ≤ i := T.min'_le i hi
    let f := fun i => i-k
    have hi : Set.InjOn f (T : Set ℕ) := by
      intro a ha b hb he
      have h₁ := hl a ha
      have h₂ := hl b hb
      unfold f at he
      omega
    have hsum : ∑ i ∈ T, Real.exp (-z)^i =
        Real.exp (-z)^k * ∑ j ∈ T.image f, Real.exp (-z)^j := by
      rw [Finset.sum_image hi,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi'
      rw [←pow_add,show k + f i = i from Nat.add_sub_of_le (hl _ hi')]
    rw [hsum]
    apply mul_le_mul _ (geometric z hz _) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (sub_nonneg.mpr
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)).le))

theorem product_bound (f : Fin r → ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (S : Finset (Fin r → ℕ)) (C : Fin r → ℝ)
    (h : ∀ i, ∀ U : Finset ℕ, ∑ j ∈ U, f i j ≤ C i) :
    ∑ b ∈ S, ∏ i, f i (b i) ≤ ∏ i, C i := by
  let T := fun i : Fin r => S.image (fun b => b i)
  have hsub : S ⊆ Fintype.piFinset T := by
    intro b hb
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hb
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun b _ _ => Finset.prod_nonneg (fun i _ => hf _ _))).trans ?_
  rw [←Finset.prod_univ_sum]
  apply Finset.prod_le_prod₀
  · exact fun i _ => Finset.sum_nonneg (fun j _ => hf i j)
  · exact fun i _ => h i _

theorem total (z : ℝ) (hz : 0 < z) (S : Finset (Fin r → ℕ)) :
    ∑ b ∈ S, decay z b ≤ (1-Real.exp (-z))⁻¹ ^ r := by
  simp_rw [decay_prod]
  simpa using product_bound (fun _ j => Real.exp (-z)^j) (fun _ _ => by positivity)
    S (fun _ => (1-Real.exp (-z))⁻¹) (fun _ => geometric z hz)

theorem tail (z : ℝ) (hz : 0 < z) (x : ℝ) (S : Finset (Fin r → ℕ))
    (hs : ∀ b ∈ S, ∃ i, x < z*b i) :
    ∑ b ∈ S, decay z b ≤ (r:ℝ) * Real.exp (-x) * (1-Real.exp (-z))⁻¹ ^ r := by
  let c := (1-Real.exp (-z))⁻¹
  let f := fun (i j : Fin r) (m : ℕ) => if i = j ∧ ¬x < z*m then 0 else Real.exp (-z)^m
  have h₁ (i : Fin r) : (∑ b ∈ S, ∏ j, f i j (b j)) ≤ Real.exp (-x) * c^r := by
    let C := fun j => if i=j then Real.exp (-x)*c else c
    have h : (∏ j, C j) = Real.exp (-x)*c^r := by
      rw [show C = fun j => (if i=j then Real.exp (-x) else 1) * c from
        funext fun j => by by_cases he : i=j <;> simp [C,he]]
      rw [Finset.prod_mul_distrib]
      simp
    rw [←h]
    apply product_bound _ (fun j m => ?_) S
    · intro j T
      by_cases he : i=j
      · subst j
        rw [show C i = Real.exp (-x)*(1-Real.exp (-z))⁻¹ by simp [C,c]]
        refine le_trans (le_of_eq ?_) (geometric_tail z hz x T)
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : x < z*j <;> simp [f,h]
      · simpa [f,C,c,he] using geometric z hz T
    · unfold f
      split <;> positivity
  calc
    _ ≤ ∑ b ∈ S, ∑ i, ∏ j, f i j (b j) := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨i,hi⟩ := hs b hb
      rw [decay_prod]
      apply le_trans _ (Finset.single_le_sum (f:=fun i => ∏ j, f i j (b j))
        (fun i _ => Finset.prod_nonneg (fun j _ => by unfold f; split <;> positivity)) (Finset.mem_univ i))
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro j _
      by_cases he : i=j
      · subst j
        simp [f,hi]
      · simp [f,he]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa [c,mul_assoc] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h₁ i)

end SelmerRank.HigherSiegel
