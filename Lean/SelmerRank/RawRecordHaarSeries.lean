import SelmerRank.RawLocalDensity

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def weightedRawDiscMass (v : FinitePrime K) (j : ℕ) : ℝ :=
  primeNorm v^((j:ℝ)/12)*rawDiscMass v j

theorem weightedRawDiscMass_nonneg (v : FinitePrime K) (j : ℕ) :
    0 ≤ weightedRawDiscMass v j :=
  mul_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _) (rawDiscMass_nonneg v j)

theorem weightedRawDiscMass_deep_le (v : FinitePrime K) (j : ℕ) :
    weightedRawDiscMass v j ≤
      2*primeNorm v^((localNatOrder v 16+localNatOrder v 27:ℕ)/2:ℝ) *
        (primeNorm v^(-5/12:ℝ))^j := by
  let L := localNatOrder v 16+localNatOrder v 27
  have hq := primeNorm_pos v
  have hmass := (rawDiscMass_le_tail v j).trans (rawDiscTail_deep_mass v j)
  have he : (j:ℝ)/12-((j-localNatOrder v 16-localNatOrder v 27+1)/2:ℕ) ≤ (L:ℝ)/2-(5/12)*(j:ℝ) := by
    have hh : j ≤ L+2*((j-localNatOrder v 16-localNatOrder v 27+1)/2) := by dsimp [L]; omega
    have hh' : (j:ℝ) ≤ (L:ℝ)+2*((j-localNatOrder v 16-localNatOrder v 27+1)/2:ℕ) := by exact_mod_cast hh
    linarith
  calc
    _ ≤ primeNorm v^((j:ℝ)/12)*(2/primeNorm v^((j-localNatOrder v 16-localNatOrder v 27+1)/2)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 2*primeNorm v^((j:ℝ)/12-((j-localNatOrder v 16-localNatOrder v 27+1)/2:ℕ)) := by
      rw [Real.rpow_sub hq,Real.rpow_natCast]
      ring
    _ ≤ 2*primeNorm v^((L:ℝ)/2-(5/12)*(j:ℝ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (primeNorm_one_le v) he) (by norm_num)
    _ = _ := by
      rw [Real.rpow_sub hq,← Real.rpow_mul_natCast hq.le]
      rw [show (-5/12:ℝ)*(j:ℝ) = -(5/12*(j:ℝ)) by ring,Real.rpow_neg hq.le]
      dsimp [L]
      ring

theorem weightedRawDiscMass_summable (v : FinitePrime K) :
    Summable (weightedRawDiscMass v) := by
  have hr : |primeNorm v^(-5/12:ℝ)| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (primeNorm_gt_one v) (by norm_num)
  exact Summable.of_nonneg_of_le (weightedRawDiscMass_nonneg v) (weightedRawDiscMass_deep_le v)
    ((summable_geometric_of_abs_lt_one hr).mul_left _)

theorem weightedRawDiscMass_tame_small (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 6) :
    weightedRawDiscMass v j ≤ 3/primeNorm v^(3/2:ℝ) := by
  have hq := primeNorm_pos v
  calc
    _ ≤ primeNorm v^((j:ℝ)/12)*(3/primeNorm v^2) := mul_le_mul_of_nonneg_left
      ((rawDiscMass_le_tail v j).trans (rawDiscTail_tame_mass v hv j hj)) (by positivity)
    _ = 3*primeNorm v^((j:ℝ)/12-2) := by rw [Real.rpow_sub hq,Real.rpow_ofNat]; ring
    _ ≤ 3*primeNorm v^(-3/2:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (primeNorm_one_le v) (by exact_mod_cast (show (j:ℝ)/12-2 ≤ -3/2 by linarith [show (j:ℝ) ≤ 6 by exact_mod_cast hj']))) (by norm_num)
    _ = _ := by rw [show (-3/2:ℝ) = -(3/2) by ring,Real.rpow_neg hq.le]; ring

theorem weightedRawDiscMass_tame_deep (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    weightedRawDiscMass v (j+7) ≤ (2/primeNorm v^(3/2:ℝ))*(primeNorm v^(-5/12:ℝ))^j := by
  have hq := primeNorm_pos v
  have he : ((j+7:ℕ):ℝ)/12-((j+7+1)/2:ℕ) ≤ -(3/2:ℝ)-(5/12)*(j:ℝ) := by
    have hh : j+7 ≤ 2*((j+7+1)/2) := by omega
    have hh' : (j:ℝ)+7 ≤ 2*((j+7+1)/2:ℕ) := by exact_mod_cast hh
    push_cast
    linarith
  calc
    _ ≤ primeNorm v^(((j+7:ℕ):ℝ)/12)*(2/primeNorm v^((j+7+1)/2)) :=
      mul_le_mul_of_nonneg_left ((rawDiscMass_le_tail v _).trans (rawDiscTail_tame_deep_mass v hv _)) (by positivity)
    _ = 2*primeNorm v^(((j+7:ℕ):ℝ)/12-((j+7+1)/2:ℕ)) := by rw [Real.rpow_sub hq,Real.rpow_natCast]; ring
    _ ≤ 2*primeNorm v^(-(3/2:ℝ)-(5/12)*(j:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (primeNorm_one_le v) he) (by norm_num)
    _ = _ := by
      rw [Real.rpow_sub hq,← Real.rpow_mul_natCast hq.le,show (-5/12:ℝ)*(j:ℝ) = -(5/12*(j:ℝ)) by ring,Real.rpow_neg hq.le,Real.rpow_neg hq.le]
      ring

def weightedRawDiscTail (v : FinitePrime K) : ℝ :=
  ∑' j : ℕ, weightedRawDiscMass v (j+2)

theorem weightedRawDiscTail_tame_le (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    weightedRawDiscTail v ≤ (15+2/(1-(2:ℝ)^(-5/12:ℝ)))/primeNorm v^(3/2:ℝ) := by
  have hq := primeNorm_pos v
  have hr : |primeNorm v^(-5/12:ℝ)| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hq.le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (primeNorm_gt_one v) (by norm_num)
  have hR : primeNorm v^(-5/12:ℝ) ≤ (2:ℝ)^(-5/12:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (primeNorm_two_le v) (by norm_num)
  have hR' : (2:ℝ)^(-5/12:ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs := (summable_nat_add_iff 2).mpr (weightedRawDiscMass_summable v)
  have hsplit := hs.sum_add_tsum_nat_add 5
  have hsmall : (∑ j ∈ Finset.range 5, weightedRawDiscMass v (j+2)) ≤ 15/primeNorm v^(3/2:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range 5, 3/primeNorm v^(3/2:ℝ) := Finset.sum_le_sum fun j hj =>
        weightedRawDiscMass_tame_small v hv (j+2) (by omega) (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by simp; ring
  have hdeep := ((summable_nat_add_iff 7).mpr (weightedRawDiscMass_summable v)).tsum_le_tsum
    (weightedRawDiscMass_tame_deep v hv) ((summable_geometric_of_abs_lt_one hr).mul_left _)
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one hr] at hdeep
  have hdeep' : (∑' j : ℕ, weightedRawDiscMass v (j+7)) ≤
      (2/primeNorm v^(3/2:ℝ))*(1-(2:ℝ)^(-5/12:ℝ))⁻¹ := hdeep.trans
    (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)) (by positivity))
  unfold weightedRawDiscTail
  rw [← hsplit]
  have he : (fun j : ℕ => weightedRawDiscMass v (j+5+2)) = fun j => weightedRawDiscMass v (j+7) := by ext j; rfl
  rw [he]
  exact (add_le_add hsmall hdeep').trans_eq (by ring)

theorem weightedRawDiscTail_summable : Summable (weightedRawDiscTail : FinitePrime K → ℝ) := by
  let C := 15+2/(1-(2:ℝ)^(-5/12:ℝ))
  let g := fun v : FinitePrime K => C/primeNorm v^(3/2:ℝ)
  have hg : Summable g := by
    simpa [g,div_eq_mul_inv] using (primeNorm_series (K:=K) (s:=3/2) (by norm_num)).mul_left C
  let f := fun v : FinitePrime K => if v ∈ wildPlaces K then weightedRawDiscTail v else g v
  have hev : ∀ᶠ v : FinitePrime K in cofinite, v ∉ wildPlaces K :=
    eventually_cofinite.mpr ((wildPlaces K).finite_toSet.subset (fun v hv => Finset.mem_coe.mpr (not_not.mp hv)))
  have hf : Summable f := hg.congr_cofinite (hev.mono fun v hv => (ite_eq_right hv).symm)
  apply Summable.of_nonneg_of_le (fun v => tsum_nonneg fun j => weightedRawDiscMass_nonneg v (j+2)) _ hf
  intro v
  by_cases hv : v ∈ wildPlaces K
  · rw [show f v = weightedRawDiscTail v from ite_eq_left hv]
    exact le_rfl
  · rw [show f v = g v from ite_eq_right hv]
    exact weightedRawDiscTail_tame_le v (by simpa using hv)

end SelmerRank
