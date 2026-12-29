import SelmerRank.DiscSquareTruncation

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def discSquareMass (S : Finset (FinitePrime K)) (v : FinitePrime K) : ℝ :=
  if v ∈ S then 0 else (localPairHaar v).real (rawDiscTail v 2)

theorem discSquareMass_nonneg (S : Finset (FinitePrime K)) (v : FinitePrime K) :
    0 ≤ discSquareMass S v := by
  unfold discSquareMass
  split <;> positivity

theorem discSquareMass_le (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S)
    (v : FinitePrime K) : discSquareMass S v ≤ 3/primeNorm v^2 := by
  unfold discSquareMass
  split_ifs with hv
  · positivity
  · exact rawDiscTail_tame_mass v (fun hw => hv (hS ((mem_wildPlaces v).mpr hw))) 2 le_rfl

def discSquareHaar (S J : Finset (FinitePrime K)) : ℝ :=
  ∏ v ∈ J, -discSquareMass S v

theorem discSquareHaar_eq (S J : Finset (FinitePrime K)) :
    discSquareHaar S J =
      if Disjoint S J then (-1:ℝ)^J.card * ∏ v ∈ J, (localPairHaar v).real (rawDiscTail v 2) else 0 := by
  by_cases hJ : Disjoint S J
  · rw [ite_eq_left hJ,discSquareHaar]
    have he (v : FinitePrime K) (hv : v ∈ J) : discSquareMass S v = (localPairHaar v).real (rawDiscTail v 2) :=
      ite_eq_right (fun hs => Finset.disjoint_left.mp hJ hs hv)
    rw [Finset.prod_congr rfl (fun v hv => congrArg Neg.neg (he v hv)),Finset.prod_neg]
  · rw [ite_eq_right hJ,discSquareHaar]
    obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp hJ
    exact Finset.prod_eq_zero hv' (by simp [discSquareMass,hv])

theorem discSquareHaar_abs (S J : Finset (FinitePrime K)) :
    |discSquareHaar S J| = ∏ v ∈ J, discSquareMass S v := by
  rw [discSquareHaar,Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [abs_neg,abs_of_nonneg (discSquareMass_nonneg S v)]

theorem discSquareHaar_weighted_summable (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) :
    Summable (fun J : Finset (FinitePrime K) => (primeSetNorm J)^(1/2:ℝ)*|discSquareHaar S J|) := by
  apply Summable.of_nonneg_of_le (fun J => mul_nonneg (Real.rpow_nonneg (primeSetNorm_pos J).le _) (abs_nonneg _)) _ (primeSubset_series (K:=K) (s:=3/2) (c:=3) (by norm_num) (by norm_num))
  intro J
  have hp : ∀ T : Finset (FinitePrime K), (∏ v ∈ T, primeNorm v)^(1/2:ℝ) = ∏ v ∈ T, primeNorm v^(1/2:ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv,Finset.prod_insert hv,Real.mul_rpow (primeNorm_pos v).le (Finset.prod_nonneg fun w _ => (primeNorm_pos w).le),ih]
  rw [discSquareHaar_abs,primeSetNorm,hp,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro v _
    exact mul_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _) (discSquareMass_nonneg S v)
  · intro v _
    calc
      _ ≤ primeNorm v^(1/2:ℝ)*(3/primeNorm v^2) := mul_le_mul_of_nonneg_left (discSquareMass_le S hS v) (Real.rpow_nonneg (primeNorm_pos v).le _)
      _ = 3/primeNorm v^(3/2:ℝ) := by
        rw [show (primeNorm v)^2 = (primeNorm v)^(2:ℝ) by norm_num,← mul_div_assoc,
          mul_comm ((primeNorm v)^(1/2:ℝ)) 3,mul_div_assoc,← Real.rpow_sub (primeNorm_pos v),
          show (1/2:ℝ)-2 = -(3/2) by norm_num,Real.rpow_neg (primeNorm_pos v).le]
        rfl

theorem discSquareHaar_abs_summable (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) :
    Summable (fun J => |discSquareHaar S J|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (discSquareHaar_weighted_summable S hS)
  intro J
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (by
    unfold primeSetNorm
    exact Finset.one_le_prod₀ fun v _ => primeNorm_one_le v) (by norm_num))

theorem discSquareHaar_hasSum (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) :
    HasSum (discSquareHaar S) (∏' v : FinitePrime K, (1-discSquareMass S v)) := by
  have hf : Summable fun v => ‖-discSquareMass S v‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((primeNorm_series (K:=K) (s:=2) (by norm_num)).mul_left 3)
    intro v
    simpa only [Real.norm_eq_abs,abs_neg,abs_of_nonneg (discSquareMass_nonneg S v),Real.rpow_ofNat,mul_one_div] using discSquareMass_le S hS v
  have h := (summable_finsetProd_of_summable_norm hf).hasSum
  rw [← tprod_one_add (summable_finsetProd_of_summable_norm hf)] at h
  change HasSum (fun J : Finset (FinitePrime K) => ∏ v ∈ J, -discSquareMass S v) _ at h
  unfold discSquareHaar
  simp only [sub_eq_add_neg]
  exact h

theorem discSquareHaar_truncation (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 1 ≤ Y →
      |(∑ J ∈ negativeCutoff K Y, discSquareHaar S J) -
        (∏' v : FinitePrime K, (1-discSquareMass S v))| ≤ B/Y^(1/2:ℝ) := by
  let w := fun J : Finset (FinitePrime K) => (primeSetNorm J)^(1/2:ℝ)*|discSquareHaar S J|
  refine ⟨∑' J, w J,tsum_nonneg fun J => mul_nonneg (Real.rpow_nonneg (primeSetNorm_pos J).le _) (abs_nonneg _),?_⟩
  intro Y hY
  let T := negativeCutoff K Y
  let f := discSquareHaar S
  have hs := (discSquareHaar_abs_summable S hS).of_abs
  have ht : Summable ((T : Set (Finset (FinitePrime K))).indicator f) :=
    summable_of_ne_finset_zero (s:=T) fun J hJ => by simp [hJ]
  have he : (∑ J ∈ T, f J) + (∑' J, if J ∈ T then 0 else f J) = ∑' J, f J := by
    rw [sum_eq_tsum_indicator]
    have he : (fun J => if J ∈ T then 0 else f J) =
        fun J => f J - (T : Set (Finset (FinitePrime K))).indicator f J := by
      funext J
      by_cases hJ : J ∈ T <;> simp [hJ]
    rw [he,← ht.tsum_add (hs.sub ht)]
    apply tsum_congr
    intro J
    ring
  have hb (J : Finset (FinitePrime K)) : |if J ∈ T then 0 else f J| ≤ w J/Y^(1/2:ℝ) := by
    by_cases hJ : J ∈ T
    · rw [ite_eq_left hJ,abs_zero]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (primeSetNorm_pos J).le _) (abs_nonneg _)) (by positivity)
    · rw [ite_eq_right hJ,le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hY) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hY)
        (le_of_lt (lt_of_not_ge (fun hh => hJ ((mem_negativeCutoff Y J).mpr hh)))) (by norm_num)) (abs_nonneg _) |>.trans_eq (mul_comm _ _)
  have hw := (discSquareHaar_weighted_summable S hS).div_const (Y^(1/2:ℝ))
  have habs := Summable.of_nonneg_of_le (fun J => abs_nonneg _) hb hw
  change |(∑ J ∈ T, f J) - _| ≤ _
  rw [← (discSquareHaar_hasSum S hS).tsum_eq,← he,sub_add_cancel_left,abs_neg,← tsum_div_const]
  calc
    _ ≤ ∑' J, |if J ∈ T then 0 else f J| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun J => if J ∈ T then 0 else f J) (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ _ := habs.tsum_le_tsum hb hw

end SelmerRank
