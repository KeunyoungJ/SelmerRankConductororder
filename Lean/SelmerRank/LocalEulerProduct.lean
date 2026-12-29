import SelmerRank.LocalDensitySeries

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def weightedLocalFactor (hC : LocalConductorInput K) (s : ℝ) (v : FinitePrime K) : ℝ :=
  ∑' j, weightedLocalDensity hC s v j

theorem localDensity_le_weighted (hC : LocalConductorInput K) {s : ℝ} (hs : 0 ≤ s)
    (v : FinitePrime K) (j : ℕ) :
    localDensity hC v j ≤ weightedLocalDensity hC s v j :=
  le_mul_of_one_le_left (localDensity_nonneg hC v j)
    (Real.one_le_rpow (primeNorm_one_le v) (mul_nonneg hs (Nat.cast_nonneg _)))

theorem weightedLocalFactor_pos (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (v : FinitePrime K) :
    0 < weightedLocalFactor hC s v := by
  have h := (localDensity_hasSum hC hS v).summable.tsum_le_tsum (localDensity_le_weighted hC hs v)
    (weightedLocalDensity_summable hC hs' v)
  rw [(localDensity_hasSum hC hS v).tsum_eq] at h
  have hq := one_lt_pow₀ (primeNorm_gt_one v) (show 10 ≠ 0 by decide)
  exact (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hq)).mpr hq)).trans_le h

theorem weightedLocalFactor_split (hC : LocalConductorInput K) {s : ℝ} (hs : s < 1)
    (v : FinitePrime K) :
    weightedLocalFactor hC s v = localDensity hC v 0 + weightedLocalTail hC s v := by
  have h := (weightedLocalDensity_summable hC hs v).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at h
  unfold weightedLocalFactor weightedLocalTail
  rw [← h]
  simp [weightedLocalDensity]

theorem localDensity_deficit (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (v : FinitePrime K) :
    1 - localDensity hC v 0 = 1 / primeNorm v^10 + weightedLocalTail hC 0 v := by
  have h := weightedLocalFactor_split hC (s := 0) (by norm_num) v
  have he : weightedLocalFactor hC 0 v = 1 - 1 / primeNorm v^10 := by
    unfold weightedLocalFactor
    simp only [weightedLocalDensity,zero_mul,Real.rpow_zero,one_mul]
    exact (localDensity_hasSum hC hS v).tsum_eq
  rw [he] at h
  linarith

theorem localDensity_deficit_summable (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    Summable (fun v : FinitePrime K => 1-localDensity hC v 0) := by
  have h := primeNorm_series (K := K) (s := 10) (by norm_num)
  have h' := weightedLocalTail_summable hC (s := 0) (by norm_num)
  apply (h.add h').congr
  intro v
  rw [localDensity_deficit hC hS v,Real.rpow_ofNat]

theorem weightedLocalFactor_defect_summable (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) {s : ℝ} (hs : s < 1) :
    Summable (fun v : FinitePrime K => weightedLocalFactor hC s v-1) := by
  apply ((localDensity_deficit_summable hC hS).neg.add (weightedLocalTail_summable hC hs)).congr
  intro v
  rw [weightedLocalFactor_split hC hs]
  ring

theorem weightedLocalFactor_product (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    HasProd (weightedLocalFactor hC s : FinitePrime K → ℝ) (∏' v, weightedLocalFactor hC s v) ∧
      0 < ∏' v : FinitePrime K, weightedLocalFactor hC s v := by
  let F := weightedLocalFactor hC s
  have hFpos := weightedLocalFactor_pos hC hS hs hs'
  have hsum := weightedLocalFactor_defect_summable hC hS hs'
  have hlog := Real.summable_log_one_add_of_summable hsum
  have hlog' : Summable (fun v => Real.log (F v)) := by simpa [F] using hlog
  exact ⟨(Real.multipliable_of_summable_log hFpos hlog').hasProd,
    (Real.rexp_tsum_eq_tprod hFpos hlog') ▸ Real.exp_pos _⟩

end SelmerRank
