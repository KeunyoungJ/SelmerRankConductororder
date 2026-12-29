import SelmerRank.LocalStratumPrecision
import Mathlib.Analysis.SpecialFunctions.Log.Summable

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def weightedLocalDensity (hC : LocalConductorInput K) (s : ℝ)
    (v : FinitePrime K) (j : ℕ) : ℝ :=
  primeNorm v^(s*(j:ℝ))*localDensity hC v j

theorem weightedLocalDensity_nonneg (hC : LocalConductorInput K) (s : ℝ)
    (v : FinitePrime K) (j : ℕ) : 0 ≤ weightedLocalDensity hC s v j :=
  mul_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _) (localDensity_nonneg hC v j)

theorem weightedLocalDensity_wild_le (hC : LocalConductorInput K) (s : ℝ)
    (v : FinitePrime K) (j : ℕ) :
    weightedLocalDensity hC s v j ≤
      (2 * primeNorm v^(wildDensityLoss v)) * (primeNorm v^(s-1))^j := by
  refine (mul_le_mul_of_nonneg_left ((localDensity_le_tail hC v j).trans
    (localQuotientTail_wild hC v j)) (Real.rpow_nonneg (primeNorm_pos v).le _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (primeNorm_pos v).le,sub_mul,one_mul,Real.rpow_sub (primeNorm_pos v),
    Real.rpow_natCast]
  ring

theorem weightedLocalDensity_tame_le (hC : LocalConductorInput K) (s : ℝ)
    (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    weightedLocalDensity hC s v (j+1) ≤
      (5 / primeNorm v^(2-s)) * (primeNorm v^(s-1))^j := by
  refine (mul_le_mul_of_nonneg_left ((localDensity_le_tail hC v (j+1)).trans
    (localQuotientTail_tame hC v hv (j+1) (by omega))) (Real.rpow_nonneg (primeNorm_pos v).le _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (primeNorm_pos v).le,sub_mul,one_mul,
    Real.rpow_sub (primeNorm_pos v) (s*(j:ℝ)) j,Real.rpow_natCast,
    Real.rpow_sub (primeNorm_pos v) 2 s,
    Real.rpow_ofNat,Nat.cast_add,Nat.cast_one,mul_add,Real.rpow_add (primeNorm_pos v),
    show j+1+1 = j+2 by omega,pow_add]
  field_simp [(primeNorm_pos v).ne']

theorem weightedLocalDensity_summable (hC : LocalConductorInput K) {s : ℝ} (hs : s < 1)
    (v : FinitePrime K) : Summable (weightedLocalDensity hC s v) := by
  have hr : |primeNorm v^(s-1)| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (primeNorm_gt_one v) (by linarith)
  exact Summable.of_nonneg_of_le (weightedLocalDensity_nonneg hC s v)
    (weightedLocalDensity_wild_le hC s v)
    ((summable_geometric_of_abs_lt_one hr).mul_left _)

def weightedLocalTail (hC : LocalConductorInput K) (s : ℝ) (v : FinitePrime K) : ℝ :=
  ∑' j : ℕ, weightedLocalDensity hC s v (j+1)

theorem weightedLocalTail_nonneg (hC : LocalConductorInput K) (s : ℝ) (v : FinitePrime K) :
    0 ≤ weightedLocalTail hC s v :=
  tsum_nonneg fun _ => weightedLocalDensity_nonneg hC s v _

theorem primeNorm_two_le (v : FinitePrime K) : 2 ≤ primeNorm v := by
  have h := primeNorm_gt_one v
  unfold primeNorm at *
  exact_mod_cast Nat.succ_le_of_lt (show 1 < v.asIdeal.absNorm by exact_mod_cast h)

theorem weightedLocalTail_tame_bound (hC : LocalConductorInput K) {s : ℝ} (hs : s < 1)
    (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    weightedLocalTail hC s v ≤ (5/(1-(2:ℝ)^(s-1))) / primeNorm v^(2-s) := by
  have hr : |primeNorm v^(s-1)| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (primeNorm_gt_one v) (by linarith)
  have hR : primeNorm v^(s-1) ≤ (2:ℝ)^(s-1) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (primeNorm_two_le v) (by linarith)
  have hR' : (2:ℝ)^(s-1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb := ((summable_nat_add_iff 1).mpr (weightedLocalDensity_summable hC hs v)).tsum_le_tsum
    (weightedLocalDensity_tame_le hC s v hv) ((summable_geometric_of_abs_lt_one hr).mul_left _)
  change weightedLocalTail hC s v ≤ ∑' j : ℕ, (5 / primeNorm v^(2-s))*(primeNorm v^(s-1))^j at hb
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one hr] at hb
  refine hb.trans ?_
  calc
    _ ≤ (5 / primeNorm v^(2-s)) * (1-(2:ℝ)^(s-1))⁻¹ := by
      apply mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith))
      exact div_nonneg (by norm_num) (Real.rpow_nonneg (primeNorm_pos v).le _)
    _ = _ := by ring

theorem weightedLocalTail_summable (hC : LocalConductorInput K) {s : ℝ} (hs : s < 1) :
    Summable (weightedLocalTail hC s : FinitePrime K → ℝ) := by
  let C := 5/(1-(2:ℝ)^(s-1))
  let g := fun v : FinitePrime K => C / primeNorm v^(2-s)
  have hg : Summable g := by
    simpa [g,div_eq_mul_inv] using (primeNorm_series (K := K) (show 1 < 2-s by linarith)).mul_left C
  let f := fun v : FinitePrime K => if v ∈ wildPlaces K then weightedLocalTail hC s v else g v
  have hev : ∀ᶠ v : FinitePrime K in cofinite, v ∉ wildPlaces K :=
    eventually_cofinite.mpr ((wildPlaces K).finite_toSet.subset (fun v hv => Finset.mem_coe.mpr (not_not.mp hv)))
  have hf : Summable f := hg.congr_cofinite (hev.mono fun v hv => (ite_eq_right hv).symm)
  apply Summable.of_nonneg_of_le (weightedLocalTail_nonneg hC s) _ hf
  intro v
  by_cases hv : v ∈ wildPlaces K
  · simp only [f,hv,ite_true,le_refl]
  · rw [show f v = g v from ite_eq_right hv]
    exact weightedLocalTail_tame_bound hC hs v (by simpa using hv)

end SelmerRank
