import SelmerRank.RawRecordPrecision
import SelmerRank.IdealDivisorCutoff

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def primitiveRecordOffset (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) : ℕ :=
  (primitive_record_linear_precision hC hS hP v).choose

def rawRecordModulus (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    {S : Finset (FinitePrime K)} (a : RawHaarIndex S) : Ideal (𝓞 K) :=
  (∏ v : S, v.val.asIdeal^(a.1 v+primitiveRecordOffset hC hS hP v.val)) *
    (∏ v : a.2.1, v.val.asIdeal^(a.2.2 v+2+6))

theorem rawRecordModulus_norm (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    {S : Finset (FinitePrime K)} (a : RawHaarIndex S) :
    ((rawRecordModulus hC hS hP a).absNorm:ℝ) ≤
      (∏ v : S, primeNorm v.val^(primitiveRecordOffset hC hS hP v.val))*(rawHaarNorm a)^4 := by
  unfold rawRecordModulus rawHaarNorm
  simp only [map_mul,map_prod,map_pow,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  change (∏ v : S, primeNorm v.val^(a.1 v+primitiveRecordOffset hC hS hP v.val))*
    (∏ v : a.2.1, primeNorm v.val^(a.2.2 v+2+6)) ≤ _
  have he : (∏ v : S, primeNorm v.val^(a.1 v+primitiveRecordOffset hC hS hP v.val)) =
      (∏ v : S, primeNorm v.val^primitiveRecordOffset hC hS hP v.val)*(∏ v : S, primeNorm v.val^a.1 v) := by
    simp only [pow_add,Finset.prod_mul_distrib,mul_comm]
  rw [he,mul_pow,← Finset.prod_pow,← Finset.prod_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun v _ => pow_nonneg (primeNorm_pos v.val).le _)
  apply mul_le_mul
  · apply Finset.prod_le_prod₀ (fun v _ => pow_nonneg (primeNorm_pos v.val).le _) (fun v _ => ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (primeNorm_one_le v.val) (by omega)
  · apply Finset.prod_le_prod₀ (fun v _ => pow_nonneg (primeNorm_pos v.val).le _)
    intro v _
    rw [← pow_mul]
    exact pow_le_pow_right₀ (primeNorm_one_le v.val) (by omega)
  · exact Finset.prod_nonneg fun v _ => pow_nonneg (primeNorm_pos v.val).le _
  · exact Finset.prod_nonneg fun v _ => pow_nonneg (pow_nonneg (primeNorm_pos v.val).le _) _

end SelmerRank
