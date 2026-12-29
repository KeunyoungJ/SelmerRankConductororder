import SelmerRank.PairSieveMoment
import SelmerRank.LocalRecord
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Signed expansion on the finite set of primes failing the zero
quotient test. A positive choice is available only at primitive,
nonsingular primes of positive quotient order. -/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace SelmerRank

theorem alternating_powerset {ι : Type} (S : Finset ι) :
    ∑ J ∈ S.powerset, (-1:ℝ)^J.card = if S = ∅ then 1 else 0 := by
  have h := Finset.prod_one_add (f := fun _ : ι => (-1:ℝ)) S
  simp only [add_neg_cancel,Finset.prod_const] at h
  rw [← h]
  by_cases hs : S = ∅
  · simp [hs]
  · simp [hs,Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)]

/-- The archimedean test depends on the positive choices only. Summing all
negative choices cancels every positive choice except the exact support. -/
theorem pairSieve_exact {ι : Type} (S P : Finset ι) (hP : P ⊆ S) (test : Finset ι → ℝ) :
    ∑ I ∈ P.powerset, ∑ J ∈ (S \ I).powerset, (-1:ℝ)^J.card * test I =
      if P = S then test S else 0 := by
  simp_rw [← Finset.sum_mul,alternating_powerset,Finset.sdiff_eq_empty_iff_subset]
  by_cases h : P = S
  · subst P
    rw [ite_eq_left rfl,Finset.sum_eq_single S]
    · simp
    · intro b hb hne
      have hsb : ¬ S ⊆ b := fun hs => hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hb) hs)
      simp [hsb]
    · simp
  · rw [ite_eq_right h,Finset.sum_eq_zero]
    intro I hi
    have hsi : ¬ S ⊆ I := fun hs => h (Finset.Subset.antisymm hP (hs.trans (Finset.mem_powerset.mp hi)))
    simp [hsi]

theorem pairSieve_term_count {ι : Type} (S P : Finset ι) (hP : P ⊆ S) :
    ∑ I ∈ P.powerset, ((S \ I).powerset.card : ℝ) ≤ (3:ℝ)^S.card := by
  calc
    _ ≤ ∑ I ∈ S.powerset, ((S \ I).powerset.card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hP) (fun _ _ _ => by positivity)
    _ = _ := by
      have h := Finset.prod_add (f := fun _ : ι => (1:ℝ)) (g := fun _ => (2:ℝ)) S
      simpa only [one_add_one_eq_two,show (1:ℝ)+2 = 3 by norm_num,Finset.prod_const,
        one_pow,one_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat] using h.symm

variable {K : Type} [Field K] [NumberField K]

/-- The bounded number of exceptional small norms controls the combinatorial
factor without an exponent depending on the number field. -/
theorem three_pow_card_primeSet (S : Finset (FinitePrime K)) :
    (3:ℝ)^S.card ≤ (3:ℝ)^(smallPrimes_finite K 8).toFinset.card *
      (primeSetNorm S)^(1/2:ℝ) := by
  let B := (smallPrimes_finite K 8).toFinset
  calc
    _ = (∏ v ∈ S, (3:ℝ)) := by simp
    _ ≤ ∏ v ∈ S, (if v ∈ B then 3 else 1) * (primeNorm v)^(1/2:ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro v hv
      by_cases hb : v ∈ B
      · rw [ite_eq_left hb]
        exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (primeNorm_one_le v) (by norm_num))
      · rw [ite_eq_right hb,one_mul]
        have hq : (8:ℝ) < primeNorm v := by
          have h := fun h => hb ((smallPrimes_finite K 8).mem_toFinset.mpr (Or.inr h))
          change ¬ v.asIdeal.absNorm ≤ 8 at h
          unfold primeNorm
          exact_mod_cast (lt_of_not_ge h)
        have hq' : (9:ℝ) ≤ primeNorm v := by
          unfold primeNorm at hq ⊢
          exact_mod_cast (show 9 ≤ v.asIdeal.absNorm from by
            have : 8 < v.asIdeal.absNorm := by exact_mod_cast hq
            omega)
        calc
          _ = (9:ℝ)^(1/2:ℝ) := by norm_num [Real.rpow_div_two_eq_sqrt]
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hq' (by norm_num)
    _ = (3:ℝ)^(S ∩ B).card * (primeSetNorm S)^(1/2:ℝ) := by
      have hp : ∏ v ∈ S, (primeNorm v)^(1/2:ℝ) = (primeSetNorm S)^(1/2:ℝ) := by
        unfold primeSetNorm
        induction S using Finset.induction_on with
        | empty => simp
        | @insert v T hv ih =>
          rw [Finset.prod_insert hv,Finset.prod_insert hv,Real.mul_rpow (primeNorm_pos v).le
            (Finset.prod_nonneg fun w _ => (primeNorm_pos w).le),ih]
      rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,hp]
      congr 2
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.inter_subset_right))
      (Real.rpow_nonneg (primeSetNorm_pos S).le _)


end SelmerRank
