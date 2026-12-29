import SelmerRank.PairSieveSupport

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def sieveBudget (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) : ℝ :=
  (c.val.absNorm:ℝ) * ((conductorQuotientIdeal hC E).absNorm:ℝ)

theorem sieveBudget_one_le (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) :
    1 ≤ sieveBudget hC E c := by
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors c))
    (by exact_mod_cast Nat.succ_le_of_lt (conductorQuotient_norm_pos hC E))

theorem primeSetNorm_bad_le (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) :
    primeSetNorm (sieveBad hC E c) ≤ sieveBudget hC E c := by
  have h := sieveTermNorm_le hC E c (I := ∅) (J := sieveBad hC E c) (by simp) (by simp)
  simpa [sieveTermNorm,sievePositiveNorm,sieveBudget] using h

def pairSieveSum (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (test : Finset (FinitePrime K) → ℝ) : ℝ :=
  ∑ I ∈ (sievePositive hC E c).powerset,
    ∑ J ∈ (sieveBad hC E c \ I).powerset, (-1:ℝ)^J.card * test I

theorem pairSieveSum_exact (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (test : Finset (FinitePrime K) → ℝ) :
    pairSieveSum hC E c test = if c = 1 then test (sieveBad hC E c) else 0 := by
  unfold pairSieveSum
  rw [pairSieve_exact _ _ (sievePositive_subset _ _ _)]
  simp only [sievePositive_eq_bad_iff]

def pairSieveTruncated (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (Y : ℝ) (test : Finset (FinitePrime K) → ℝ) : ℝ :=
  ∑ I ∈ (sievePositive hC E c).powerset,
    ∑ J ∈ (sieveBad hC E c \ I).powerset,
      if sieveTermNorm hC E I J ≤ Y then (-1:ℝ)^J.card * test I else 0

theorem pairSieveTruncated_error (hC : LocalConductorInput K) (E : IsoClass K)
    (c : IntegralContent K) {Y s : ℝ} (hY : 1 ≤ Y) (hs : 1 ≤ s)
    (test : Finset (FinitePrime K) → ℝ) (ht : ∀ I, |test I| ≤ 1) :
    |pairSieveSum hC E c test - pairSieveTruncated hC E c Y test| ≤
      (3:ℝ)^(smallPrimes_finite K 8).toFinset.card * (sieveBudget hC E c)^s / Y^(1/2:ℝ) := by
  let S := sieveBad hC E c
  let P := sievePositive hC E c
  let b := sieveBudget hC E c
  let C := (3:ℝ)^(smallPrimes_finite K 8).toFinset.card
  have hb : 1 ≤ b := sieveBudget_one_le hC E c
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hy0 : 0 < Y := zero_lt_one.trans_le hY
  by_cases hsmall : b ≤ Y
  · have he : pairSieveSum hC E c test = pairSieveTruncated hC E c Y test := by
      unfold pairSieveSum pairSieveTruncated
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro J hJ
      rw [ite_eq_left ((sieveTermNorm_le hC E c (Finset.mem_powerset.mp hI)
        (Finset.mem_powerset.mp hJ)).trans hsmall)]
    rw [he,sub_self,abs_zero]
    positivity
  · have hlarge : Y < b := lt_of_not_ge hsmall
    have hcount : |pairSieveSum hC E c test - pairSieveTruncated hC E c Y test| ≤
        (3:ℝ)^S.card := by
      unfold pairSieveSum pairSieveTruncated
      simp_rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ I ∈ P.powerset, |∑ J ∈ (S \ I).powerset,
            ((-1:ℝ)^J.card*test I - (if sieveTermNorm hC E I J ≤ Y then (-1:ℝ)^J.card*test I else 0))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ I ∈ P.powerset, ((S \ I).powerset.card:ℝ) := by
          apply Finset.sum_le_sum
          intro I hI
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          rw [show ((S \ I).powerset.card:ℝ) = ∑ J ∈ (S \ I).powerset, (1:ℝ) by simp]
          apply Finset.sum_le_sum
          intro J hJ
          by_cases h : sieveTermNorm hC E I J ≤ Y
          · simp [h]
          · simpa [h,abs_mul,abs_pow] using ht I
        _ ≤ _ := pairSieve_term_count S P (sievePositive_subset _ _ _)
    calc
      _ ≤ (3:ℝ)^S.card := hcount
      _ ≤ C*(primeSetNorm S)^(1/2:ℝ) := three_pow_card_primeSet S
      _ ≤ C*b^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (primeSetNorm_pos S).le
          (primeSetNorm_bad_le hC E c) (by norm_num)) (by positivity)
      _ ≤ C*b^s / Y^(1/2:ℝ) := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hy0 _)]
        calc
          _ ≤ b^(1/2:ℝ)*b^(1/2:ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0.le hlarge.le (by norm_num)) (by positivity)
          _ = b := by rw [← Real.rpow_add hb0]; norm_num
          _ ≤ b^s := by simpa using (Real.rpow_le_rpow_of_exponent_le hb hs)

end SelmerRank
