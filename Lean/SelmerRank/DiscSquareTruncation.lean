import SelmerRank.DiscSquareCylinder
import SelmerRank.NegativeHaar
import SelmerRank.SignedVolumeSeries

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter WeierstrassCurve
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem primeSetNorm_record_le (a : IntegralContent K) (Z : ℝ) (p : Pair K)
    (hp : p ∈ rawPairs a Z) (S J : Finset (FinitePrime K)) (hJ : J ⊆ rawRecordedPrimes p) :
    primeSetNorm J ≤ rawRecordNorm S p := by
  have hJc : ∀ᶠ v in cofinite, (if v ∈ J then (1:ℤ) else 0) = 0 :=
    eventually_cofinite.mpr (J.finite_toSet.subset fun v hv => by
      by_contra hn
      exact hv (by simp [show v ∉ J from hn]))
  have hco : ∀ᶠ v in cofinite, rawRecordOrder S p v = 0 :=
    (ordPrime_cofinite (shortCurve p).Δ').mono fun v hv => by simp [rawRecordOrder,rawDiscOrder,hv]
  have hb (v : FinitePrime K) : (if v ∈ J then (1:ℤ) else 0) ≤ rawRecordOrder S p v := by
    by_cases hv : v ∈ J
    · have h := (rawRecordedPrimes_mem p v).mp (hJ hv)
      simp [hv,rawRecordOrder,h,show (1:ℤ) ≤ rawDiscOrder p v by omega]
    · simp only [hv,ite_false,rawRecordOrder]
      split
      · exact rawDiscOrder_nonneg a Z p hp v
      · exact le_rfl
  have hh := orderProduct_mono _ _ hJc hco hb
  rw [orderProduct_indicator] at hh
  simpa [primeSetNorm,rawRecordNorm] using hh

theorem negativeTruncated_eq_of_norm_le {B : Finset (FinitePrime K)} {Y : ℝ}
    (hB : primeSetNorm B ≤ Y) : negativeSum B = negativeTruncated B Y := by
  unfold negativeSum negativeTruncated
  apply Finset.sum_congr rfl
  intro J hJ
  rw [ite_eq_left]
  apply le_trans _ hB
  unfold primeSetNorm
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.mem_powerset.mp hJ)
    (fun v _ => (primeNorm_pos v).le) (fun v _ _ => primeNorm_one_le v)

theorem negativeTruncated_abs_bound (B : Finset (FinitePrime K)) (Y : ℝ) :
    |negativeSum B - negativeTruncated B Y| ≤ (3:ℝ)^B.card := by
  unfold negativeSum negativeTruncated
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _J ∈ B.powerset, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro J _
      by_cases hJ : primeSetNorm J ≤ Y <;> simp [hJ,abs_pow]
    _ = (2:ℝ)^B.card := by simp
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem rawSquareFreeOutside_truncation (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (a : IntegralContent K) (S : Finset (FinitePrime K))
    (hS : wildPlaces K ∪ contentSupport a ⊆ S) (b : ℝ) (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (C : LocalCylinderData S) (Z W : ℝ) (s : RealPlaces K → Bool),
      1 ≤ Z → ∀ Y ≥ orderProduct (recordFixedOrder a S)*Z^b,
      |((rawSquareFreeOutside C a Z W s).card : ℝ) -
        ∑ J ∈ negativeCutoff K Y, rawDiscSquareTerm C J a Z W s| ≤ B*Z^(5/6-b/104) := by
  obtain ⟨B,hB,hbound⟩ := rawRecordNorm_weighted_saving hA hC a S hS b hb
  refine ⟨B,hB,?_⟩
  intro C Z W s hZ Y hY
  let T := rawCylinderBase C a Z W s
  let bad := fun p : Pair K => rawRecordedPrimes p \ S
  have he : ((rawSquareFreeOutside C a Z W s).card:ℝ) = ∑ p ∈ T, negativeSum (bad p) := by
    simp_rw [negativeSum,alternating_powerset,bad,Finset.sdiff_eq_empty_iff_subset]
    rw [rawSquareFreeOutside,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> norm_num
  rw [he]
  simp_rw [rawDiscSquareTerm_eq _ _ _ (fun v hv => hS (Finset.mem_union_right _ hv))]
  rw [Finset.sum_comm]
  simp_rw [← negativeTruncated_reindex]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let D := orderProduct (recordFixedOrder a S)*Z^b
  calc
    _ ≤ ∑ p ∈ T, if D < rawRecordNorm S p then (3:ℝ)^(rawRecordedPrimes p).card else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have hsub : bad p ⊆ rawRecordedPrimes p := Finset.sdiff_subset
      by_cases hlarge : D < rawRecordNorm S p
      · rw [ite_eq_left hlarge]
        exact (negativeTruncated_abs_bound _ _).trans
          (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub))
      · rw [ite_eq_right hlarge, negativeTruncated_eq_of_norm_le
          ((primeSetNorm_record_le a Z p hp' S (bad p) hsub).trans ((le_of_not_gt hlarge).trans hY)),
          sub_self,abs_zero]
    _ ≤ ∑ p ∈ rawPairs a Z, if D < rawRecordNorm S p then (3:ℝ)^(rawRecordedPrimes p).card else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by split <;> positivity)
    _ ≤ _ := by rw [← Finset.sum_filter]; exact hbound Z hZ

end SelmerRank
