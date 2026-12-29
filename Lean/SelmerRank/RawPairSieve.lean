import SelmerRank.RawPairMoment
import SelmerRank.PairSieveCutoff

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The empirical truncation error uniformly over the raw lattice points,
before imposing primitivity or the conductor cutoff. -/
theorem rawPairSieve_error (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (Z Y : ℝ) (T : Finset (Pair K))
      (excess : Pair K → IntegralContent K) (test : Pair K → Finset (FinitePrime K) → ℝ),
      0 < Z → 1 ≤ Y →
      (∀ p ∈ T, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
        contentIdeal p = (a.val:NFFractionalIdeal K)*((excess p).val:NFFractionalIdeal K) ∧ pairHeightAt a p ≤ Z) →
      (∀ p ∈ T, ∀ I, |test p I| ≤ 1) →
      |(∑ p ∈ T, pairSieveSum hC (pairClass p) (excess p) (test p)) -
        ∑ p ∈ T, pairSieveTruncated hC (pairClass p) (excess p) Y (test p)| ≤
        C * Z^(s-1/6) / Y^(1/2:ℝ) := by
  obtain ⟨C,hC0,hbound⟩ := rawPairMoment hA hC hs
  let B := (3:ℝ)^(smallPrimes_finite K 8).toFinset.card
  have hB : 0 ≤ B := by positivity
  refine ⟨B*C,mul_nonneg hB hC0,?_⟩
  intro a Z Y T excess test hZ hY hT ht
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ T, B*(sieveBudget hC (pairClass p) (excess p))^s / Y^(1/2:ℝ) :=
      Finset.sum_le_sum fun p hp => pairSieveTruncated_error hC _ _ hY hs.le _ (ht p hp)
    _ = B * (∑ p ∈ T, (sieveBudget hC (pairClass p) (excess p))^s) / Y^(1/2:ℝ) := by
      rw [Finset.mul_sum,Finset.sum_div]
    _ ≤ B*(C * Z^(s-1/6))/Y^(1/2:ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound a Z T excess hZ hT) hB) (by positivity)
    _ = _ := by ring

theorem sieveBad_norm_exact (hC : LocalConductorInput K) (E : IsoClass K) :
    sievePositiveNorm hC E (sieveBad hC E 1) = (conductorQuotientIdeal hC E).absNorm := by
  rw [conductorQuotientIdeal,idealOfOrders_norm _ (quotientExponent_cofinite hC E),
    orderProduct_eq_prod _ (sieveBad hC E 1) (by
      intro v hv
      have h : ¬¬ (contentAt (1 : IntegralContent K) v = 0 ∧ quotientExponent hC E v = 0) :=
        fun h => hv ((mem_sieveBad _ _ _ _).mpr h)
      simp [(not_not.mp h).2])]
  unfold sievePositiveNorm
  simp [zpow_natCast]

/-- The exact test with fixed archimedean height and actual conductor
norm. For exact content the positive norm is the quotient ideal norm. -/
theorem rawPairSieve_conductor_exact (hC : LocalConductorInput K)
    (a c : IntegralContent K) (p : Pair K) (h : contentIdeal p =
      (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) (X : ℝ) :
    pairSieveSum hC (pairClass p) c (fun I =>
      ind (pairHeightAt a p * archDiscriminantRatio p < X*sievePositiveNorm hC (pairClass p) I)) =
      ind (c = 1 ∧ ((actualConductorData hC).candidateNorm (pairClass p):ℝ) < X) := by
  rw [pairSieveSum_exact]
  by_cases hc : c = 1
  · subst c
    rw [ite_eq_left rfl,sieveBad_norm_exact,pairHeightAt_eq a 1 p h]
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul,true_and]
    rw [← classArchRatio_eq]
    change ind (correctedHeight (pairClass p) * classArchRatio (pairClass p) < X * (conductorQuotientIdeal hC (pairClass p)).absNorm) = _
    rw [← conductor_height_identity hC (pairClass p)]
    have hD : (0:ℝ) < (conductorQuotientIdeal hC (pairClass p)).absNorm := by
      exact_mod_cast conductorQuotient_norm_pos hC (pairClass p)
    exact congrArg ind (propext (mul_lt_mul_iff_left₀ hD))
  · simp [hc,ind]

end SelmerRank
