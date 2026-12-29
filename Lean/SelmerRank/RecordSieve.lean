import SelmerRank.PairSieveExpansion
import SelmerRank.LocalRecord

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField BigOperators
open Filter

namespace SelmerRank

/-- The selected records are I and the additional valuation constraints
are J. This identity needs no multiplicative hypothesis on Ψ. -/
theorem recordSieve_exact {ι : Type} (A : Finset ι) (w : ι → ℝ)
    (Ψ : Finset ι → ℝ) :
    ∑ I ∈ A.powerset, ∑ J ∈ (A \ I).powerset, (-1:ℝ)^J.card *
      ((∏ v ∈ I, w v)*Ψ I) = (∏ v ∈ A, w v)*Ψ A := by
  simpa using pairSieve_exact A A ((Finset.Subset.refl A)) (fun I => (∏ v ∈ I, w v)*Ψ I)

theorem recordSieve_absolute {ι : Type} (A : Finset ι) (w : ι → ℝ)
    (hw : ∀ v ∈ A, |w v| ≤ 1) (Ψ : Finset ι → ℝ) (hΨ : ∀ I ⊆ A, |Ψ I| ≤ 1) :
    ∑ I ∈ A.powerset, ∑ J ∈ (A \ I).powerset,
      |(-1:ℝ)^J.card * ((∏ v ∈ I, w v)*Ψ I)| ≤ (3:ℝ)^A.card := by
  apply le_trans _ (pairSieve_term_count A A (Finset.Subset.refl A))
  apply Finset.sum_le_sum
  intro I hI
  rw [← show (∑ J ∈ (A \ I).powerset, (1:ℝ)) = ((A \ I).powerset.card:ℝ) from by simp]
  apply Finset.sum_le_sum
  intro J _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul,Finset.abs_prod]
  calc
    _ ≤ 1 * |Ψ I| := mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun v hv => hw v (Finset.mem_powerset.mp hI hv)) |>.trans_eq (by simp)) (abs_nonneg _)
    _ ≤ 1 := by rw [one_mul]; exact hΨ I (Finset.mem_powerset.mp hI)

variable {K : Type} [Field K] [NumberField K]

theorem three_pow_primeSet_small_exponent (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (FinitePrime K), (3:ℝ)^S.card ≤ C*(primeSetNorm S)^ε := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((3:ℝ)^(1/ε))
  let B := (smallPrimes_finite K N).toFinset
  refine ⟨(3:ℝ)^B.card,by positivity,fun S => ?_⟩
  calc
    _ = ∏ v ∈ S, (3:ℝ) := by simp
    _ ≤ ∏ v ∈ S, (if v ∈ B then 3 else 1)*primeNorm v^ε := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro v hv
      by_cases hb : v ∈ B
      · rw [ite_eq_left hb]
        exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (primeNorm_one_le v) he.le)
      · rw [ite_eq_right hb,one_mul]
        have hq : (N:ℝ) < primeNorm v := by
          apply lt_of_not_ge
          intro h
          apply hb
          apply (smallPrimes_finite K N).mem_toFinset.mpr
          right
          unfold primeNorm at h
          exact_mod_cast h
        have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (3:ℝ)^(1/ε)) (hN.trans hq.le) he.le
        rw [← Real.rpow_mul (by norm_num),div_mul_cancel₀ _ he.ne',Real.rpow_one] at hh
        exact hh
    _ = (3:ℝ)^(S ∩ B).card * (primeSetNorm S)^ε := by
      have hp : ∏ v ∈ S, primeNorm v ^ ε = (primeSetNorm S)^ε := by
        unfold primeSetNorm
        induction S using Finset.induction_on with
        | empty => simp
        | @insert v T hv ih =>
          rw [Finset.prod_insert hv,Finset.prod_insert hv,Real.mul_rpow (primeNorm_pos v).le
            (Finset.prod_nonneg fun w _ => (primeNorm_pos w).le),ih]
      rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,hp]
      congr 2
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.inter_subset_right)) (Real.rpow_nonneg (primeSetNorm_pos S).le _)

/-- Enlarging the special set simply adds the low-order records there.
Restriction recovers the original record using its stored order. -/
def restrictLocalRecord (S : Finset (FinitePrime K)) (b : FinitePrime K → Option (ℕ × ℕ)) :
    FinitePrime K → Option (ℕ × ℕ) :=
  fun v => (b v).filter (fun lf => decide (v ∈ S ∨ 2 ≤ lf.1))

theorem restrictLocalRecord_class (hC : LocalConductorInput K) {S T : Finset (FinitePrime K)}
    (hST : S ⊆ T) (E : IsoClass K) :
    restrictLocalRecord S (localRecord hC T (classFiniteData E)) =
      localRecord hC S (classFiniteData E) := by
  funext v
  simp only [restrictLocalRecord,classRecord_eq]
  have hnon := primitiveDisc_nonneg v E
  have hn : (2:ℤ) ≤ primitiveDisc v E ↔ 2 ≤ (primitiveDisc v E).toNat := by omega
  simp only [hn]
  by_cases hs : v ∈ S ∨ 2 ≤ (primitiveDisc v E).toNat
  · have ht : v ∈ T ∨ 2 ≤ (primitiveDisc v E).toNat := hs.elim (fun hh => Or.inl (hST hh)) Or.inr
    rw [ite_eq_left ht,ite_eq_left hs]
    simp only [Option.filter,decide_eq_true hs,ite_true]
  · rw [ite_eq_right hs]
    split_ifs with ht
    · simp [Option.filter,decide_eq_false hs]
    · rfl

end SelmerRank
