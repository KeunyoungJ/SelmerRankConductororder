import SelmerRank.SieveEuler
import SelmerRank.SieveIndexTerms

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def negativeIndex (J : Finset (FinitePrime K)) : LocalExponentList K :=
  ⟨J,fun _ => 0⟩

theorem negativeIndex_injective : Function.Injective (@negativeIndex K _ _) :=
  fun _ _ h => congrArg Sigma.fst h

theorem negativeIndex_norm (J : Finset (FinitePrime K)) :
    signedSieveNorm (negativeIndex J) = primeSetNorm J := by
  unfold signedSieveNorm negativeIndex signedLocalExponent primeSetNorm
  simp [Finset.prod_attach]

def negativeCutoff (K : Type) [Field K] [NumberField K] (Y : ℝ) : Finset (Finset (FinitePrime K)) :=
  ((signedSieveCutoff K Y).filter (fun i => ∀ v : i.1, i.2 v = 0)).image Sigma.fst

theorem mem_negativeCutoff (Y : ℝ) (J : Finset (FinitePrime K)) :
    J ∈ negativeCutoff K Y ↔ primeSetNorm J ≤ Y := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi',hz⟩ := Finset.mem_filter.mp hi
    have he : i = negativeIndex i.1 := sieveIndex_ext _ _ rfl (fun v _ _ => hz v)
    rw [← negativeIndex_norm,← he]
    exact (mem_signedSieveCutoff Y i).mp hi'
  · intro h
    refine Finset.mem_image.mpr ⟨negativeIndex J,Finset.mem_filter.mpr ⟨?_,fun _ => rfl⟩,rfl⟩
    rwa [mem_signedSieveCutoff,negativeIndex_norm]

theorem negativeCutoff_card :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ((negativeCutoff K Y).card:ℝ) ≤ C*Y^2 := by
  obtain ⟨C,hC,h⟩ := signedSieveCutoff_card (K:=K)
  refine ⟨C,hC,?_⟩
  intro Y hY
  have hc : (negativeCutoff K Y).card ≤ (signedSieveCutoff K Y).card :=
    Finset.card_le_card_of_injOn negativeIndex
      (fun J hJ => (mem_signedSieveCutoff Y _).mpr (by rw [negativeIndex_norm]; exact (mem_negativeCutoff Y J).mp hJ))
      negativeIndex_injective.injOn
  exact (by exact_mod_cast hc : ((negativeCutoff K Y).card:ℝ) ≤ (signedSieveCutoff K Y).card).trans (h Y hY)

def negativeSum (B : Finset (FinitePrime K)) : ℝ :=
  ∑ J ∈ B.powerset, (-1:ℝ)^J.card

def negativeTruncated (B : Finset (FinitePrime K)) (Y : ℝ) : ℝ :=
  ∑ J ∈ B.powerset, if primeSetNorm J ≤ Y then (-1:ℝ)^J.card else 0

theorem negativeTruncated_reindex (B : Finset (FinitePrime K)) (Y : ℝ) :
    negativeTruncated B Y = ∑ J ∈ negativeCutoff K Y, if J ⊆ B then (-1:ℝ)^J.card else 0 := by
  rw [negativeTruncated,← Finset.sum_filter,← Finset.sum_filter]
  congr 1
  ext J
  simp [mem_negativeCutoff,Finset.mem_powerset,and_comm]

theorem negativeTruncated_error (hC : LocalConductorInput K) (E : IsoClass K)
    (c : IntegralContent K) (B : Finset (FinitePrime K)) (hB : B ⊆ sieveBad hC E c)
    {Y s : ℝ} (hY : 1 ≤ Y) (hs : 1 ≤ s) :
    |negativeSum B - negativeTruncated B Y| ≤
      (3:ℝ)^(smallPrimes_finite K 8).toFinset.card*(sieveBudget hC E c)^s/Y^(1/2:ℝ) := by
  let b := sieveBudget hC E c
  let C := (3:ℝ)^(smallPrimes_finite K 8).toFinset.card
  have hb : 1 ≤ b := sieveBudget_one_le hC E c
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hy0 : 0 < Y := zero_lt_one.trans_le hY
  have hnorm : primeSetNorm B ≤ b := by
    apply le_trans _ (primeSetNorm_bad_le hC E c)
    unfold primeSetNorm
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hB (fun v _ => (primeNorm_pos v).le) (fun v _ _ => primeNorm_one_le v)
  by_cases hsmall : b ≤ Y
  · have he : negativeSum B = negativeTruncated B Y := by
      unfold negativeSum negativeTruncated
      apply Finset.sum_congr rfl
      intro J hJ
      rw [ite_eq_left (le_trans (le_trans _ hnorm) hsmall)]
      unfold primeSetNorm
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.mem_powerset.mp hJ) (fun v _ => (primeNorm_pos v).le) (fun v _ _ => primeNorm_one_le v)
    rw [he,sub_self,abs_zero]
    positivity
  · have hlarge : Y < b := lt_of_not_ge hsmall
    have hc : |negativeSum B-negativeTruncated B Y| ≤ (3:ℝ)^B.card := by
      unfold negativeSum negativeTruncated
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ J ∈ B.powerset, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro J _
          by_cases hJ : primeSetNorm J ≤ Y <;> simp [hJ,abs_pow]
        _ = (2:ℝ)^B.card := by simp
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ (3:ℝ)^B.card := hc
      _ ≤ C*(primeSetNorm B)^(1/2:ℝ) := three_pow_card_primeSet B
      _ ≤ C*b^(1/2:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (primeSetNorm_pos B).le hnorm (by norm_num)) (by positivity)
      _ ≤ _ := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hy0 _)]
        calc
          _ ≤ b^(1/2:ℝ)*b^(1/2:ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hy0.le hlarge.le (by norm_num)) (by positivity)
          _ = b := by rw [← Real.rpow_add hb0]; norm_num
          _ ≤ b^s := by simpa using Real.rpow_le_rpow_of_exponent_le hb hs

end SelmerRank
