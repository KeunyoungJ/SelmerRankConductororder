import SelmerRank.LocalIdealSeries

set_option autoImplicit false
noncomputable section
open Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def sieveNegativeMass (hC : LocalConductorInput K) (v : FinitePrime K) : ℝ :=
  1-localDensity hC v 0

theorem sieveNegativeMass_nonneg (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (v : FinitePrime K) : 0 ≤ sieveNegativeMass hC v := by
  unfold sieveNegativeMass
  rw [localDensity_deficit hC hS]
  exact add_nonneg (by positivity) (weightedLocalTail_nonneg hC 0 v)

theorem weighted_negative_summable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun v : FinitePrime K => primeNorm v^r * sieveNegativeMass hC v) := by
  have hlocal (v : FinitePrime K) : primeNorm v^r * weightedLocalTail hC 0 v ≤
      weightedLocalTail hC r v := by
    unfold weightedLocalTail
    rw [← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro j
      simp only [weightedLocalDensity,zero_mul,Real.rpow_zero,one_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (primeNorm_one_le v) (by push_cast; nlinarith))
        (localDensity_nonneg hC v _)
    · exact ((summable_nat_add_iff 1).mpr (weightedLocalDensity_summable hC (by norm_num : (0:ℝ)<1) v)).mul_left _
    · exact (summable_nat_add_iff 1).mpr (weightedLocalDensity_summable hC hr' v)
  have hsum := (primeNorm_series (K := K) (s := 10-r) (by linarith)).add (weightedLocalTail_summable hC hr')
  apply Summable.of_nonneg_of_le (fun v => mul_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _) (sieveNegativeMass_nonneg hC hS v)) _ hsum
  intro v
  unfold sieveNegativeMass
  rw [localDensity_deficit hC hS,mul_add]
  have hpow : primeNorm v^r*(1/primeNorm v^10) = 1/primeNorm v^(10-r) := by
    rw [Real.rpow_sub (primeNorm_pos v),Real.rpow_ofNat]
    field_simp
  rw [hpow]
  exact add_le_add le_rfl (hlocal v)

def signedLocalExponent (j : ℕ) : ℕ := max 1 j

/-- Label 0 denotes a negative choice. A positive label is the exact
positive quotient exponent. Both carry a positive absolute mass. -/
def signedLocalMass (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) : ℝ :=
  if j = 0 then sieveNegativeMass hC v else localDensity hC v j

def weightedSignedLocal (hC : LocalConductorInput K) (r : ℝ) (v : FinitePrime K) (j : ℕ) : ℝ :=
  primeNorm v^(r*(signedLocalExponent j:ℝ)) * signedLocalMass hC v j

theorem weightedSignedLocal_zero (hC : LocalConductorInput K) (r : ℝ) (v : FinitePrime K) :
    weightedSignedLocal hC r v 0 = primeNorm v^r * sieveNegativeMass hC v := by
  simp [weightedSignedLocal,signedLocalExponent,signedLocalMass]

theorem weightedSignedLocal_succ (hC : LocalConductorInput K) (r : ℝ) (v : FinitePrime K) (j : ℕ) :
    weightedSignedLocal hC r v (j+1) = weightedLocalDensity hC r v (j+1) := by
  simp [weightedSignedLocal,signedLocalExponent,signedLocalMass,weightedLocalDensity]

theorem weightedSignedLocal_nonneg (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (r : ℝ) (v : FinitePrime K) (j : ℕ) : 0 ≤ weightedSignedLocal hC r v j := by
  cases j with
  | zero => rw [weightedSignedLocal_zero]; exact mul_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _) (sieveNegativeMass_nonneg hC hS v)
  | succ j => rw [weightedSignedLocal_succ]; exact weightedLocalDensity_nonneg hC r v _

theorem weightedSignedLocal_summable (hC : LocalConductorInput K) {r : ℝ} (hr : r < 1) (v : FinitePrime K) :
    Summable (weightedSignedLocal hC r v) := by
  apply (summable_nat_add_iff 1).mp
  apply ((summable_nat_add_iff 1).mpr (weightedLocalDensity_summable hC hr v)).congr
  intro j
  rw [weightedSignedLocal_succ]

def weightedSignedTail (hC : LocalConductorInput K) (r : ℝ) (v : FinitePrime K) : ℝ :=
  ∑' j, weightedSignedLocal hC r v j

theorem weightedSignedTail_eq (hC : LocalConductorInput K) {r : ℝ} (hr : r < 1) (v : FinitePrime K) :
    weightedSignedTail hC r v = primeNorm v^r * sieveNegativeMass hC v + weightedLocalTail hC r v := by
  have h := (weightedSignedLocal_summable hC hr v).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,weightedSignedLocal_zero,weightedSignedLocal_succ] at h
  exact h.symm

theorem weightedSignedTail_summable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (weightedSignedTail hC r : FinitePrime K → ℝ) :=
  ((weighted_negative_summable hC hS hr hr').add (weightedLocalTail_summable hC hr')).congr
    (fun v => (weightedSignedTail_eq hC hr' v).symm)

def signedSieveWeight (hC : LocalConductorInput K) (r : ℝ) (a : LocalExponentList K) : ℝ :=
  ∏ v : a.1, weightedSignedLocal hC r v (a.2 v)

theorem signedSieveWeight_nonneg (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (r : ℝ) (a : LocalExponentList K) : 0 ≤ signedSieveWeight hC r a :=
  Finset.prod_nonneg fun v _ => weightedSignedLocal_nonneg hC hS r v _

theorem signedSieveWeight_summable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (signedSieveWeight hC r) := by
  rw [summable_sigma_of_nonneg (signedSieveWeight_nonneg hC hS r)]
  have h (S : Finset (FinitePrime K)) :
      HasSum (fun a : S → ℕ => signedSieveWeight hC r ⟨S,a⟩)
        (∏ v ∈ S, weightedSignedTail hC r v) := by
    have hh := hasSum_pi_product (fun v : S => weightedSignedLocal hC r v)
      (fun v => weightedSignedLocal_summable hC hr' v) (fun v j => weightedSignedLocal_nonneg hC hS r v j)
    change HasSum _ (∏ v ∈ S.attach, weightedSignedTail hC r v) at hh
    rw [Finset.prod_attach] at hh
    exact hh
  refine ⟨fun S => (h S).summable,?_⟩
  simp_rw [(h _).tsum_eq]
  exact summable_finsetProd_of_summable_nonneg
    (fun v => tsum_nonneg (weightedSignedLocal_nonneg hC hS r v))
    (weightedSignedTail_summable hC hS hr hr')

def signedSieveNorm (a : LocalExponentList K) : ℝ :=
  ∏ v : a.1, primeNorm v.val ^ signedLocalExponent (a.2 v)

theorem signedSieveNorm_one_le (a : LocalExponentList K) : 1 ≤ signedSieveNorm a :=
  Finset.one_le_prod₀ fun v _ => one_le_pow₀ (primeNorm_one_le v.val)

theorem signedSieveWeight_factor (hC : LocalConductorInput K) (r : ℝ) (a : LocalExponentList K) :
    signedSieveWeight hC r a = (signedSieveNorm a)^r * signedSieveWeight hC 0 a := by
  unfold signedSieveWeight signedSieveNorm weightedSignedLocal
  simp only [zero_mul,Real.rpow_zero,one_mul,Finset.prod_mul_distrib]
  congr 1
  have he (S : Finset a.1) : (∏ v ∈ S, primeNorm v.val ^ signedLocalExponent (a.2 v))^r =
      ∏ v ∈ S, primeNorm v.val^(r*(signedLocalExponent (a.2 v):ℝ)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv,Finset.prod_insert hv,Real.mul_rpow (pow_nonneg (primeNorm_pos v.val).le _)
        (Finset.prod_nonneg fun w _ => pow_nonneg (primeNorm_pos w.val).le _),ih,← Real.rpow_natCast_mul (primeNorm_pos v.val).le,mul_comm r]
  exact (he Finset.univ).symm

end SelmerRank
