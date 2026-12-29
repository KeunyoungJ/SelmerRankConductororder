import SelmerRank.RawRecordHaarSeries

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- A record includes an exponent at every special prime and a finite
set of further primes, whose exponents start at 2. We can sum over the
larger index space allowing overlap, since all masses are nonnegative. -/
abbrev RawHaarIndex (S : Finset (FinitePrime K)) :=
  (S → ℕ) × LocalExponentList K

def rawHaarNorm {S : Finset (FinitePrime K)} (a : RawHaarIndex S) : ℝ :=
  (∏ v : S, primeNorm v.val^a.1 v)*(∏ v : a.2.1, primeNorm v.val^(a.2.2 v+2))

def rawHaarMass {S : Finset (FinitePrime K)} (a : RawHaarIndex S) : ℝ :=
  (∏ v : S, rawDiscMass v.val (a.1 v))*(∏ v : a.2.1, 2*rawDiscMass v.val (a.2.2 v+2))

def weightedRawHaarMass {S : Finset (FinitePrime K)} (a : RawHaarIndex S) : ℝ :=
  (∏ v : S, weightedRawDiscMass v.val (a.1 v))*(∏ v : a.2.1, 2*weightedRawDiscMass v.val (a.2.2 v+2))

theorem rawHaarNorm_pos {S : Finset (FinitePrime K)} (a : RawHaarIndex S) : 0 < rawHaarNorm a :=
  mul_pos (Finset.prod_pos fun v _ => pow_pos (primeNorm_pos v.val) _) (Finset.prod_pos fun v _ => pow_pos (primeNorm_pos v.val) _)

theorem rawHaarMass_nonneg {S : Finset (FinitePrime K)} (a : RawHaarIndex S) : 0 ≤ rawHaarMass a :=
  mul_nonneg (Finset.prod_nonneg fun v _ => rawDiscMass_nonneg v.val _) (Finset.prod_nonneg fun v _ => mul_nonneg (by norm_num) (rawDiscMass_nonneg v.val _))

theorem rawHaarMass_factor {S : Finset (FinitePrime K)} (a : RawHaarIndex S) :
    weightedRawHaarMass a = (rawHaarNorm a)^(1/12:ℝ)*rawHaarMass a := by
  have hp {ι : Type} (T : Finset ι) (q : ι → ℝ) (n : ι → ℕ) (hq : ∀ v, 0 < q v) :
      (∏ v ∈ T, q v^n v)^(1/12:ℝ) = ∏ v ∈ T, q v^((n v:ℝ)/12) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv,Finset.prod_insert hv,Real.mul_rpow (pow_nonneg (hq v).le _)
        (Finset.prod_nonneg fun w _ => pow_nonneg (hq w).le _),ih,← Real.rpow_natCast_mul (hq v).le]
      congr 2
      ring
  unfold weightedRawHaarMass rawHaarNorm rawHaarMass weightedRawDiscMass
  rw [Real.mul_rpow (Finset.prod_nonneg fun v _ => pow_nonneg (primeNorm_pos v.val).le _)
    (Finset.prod_nonneg fun v _ => pow_nonneg (primeNorm_pos v.val).le _),hp, hp]
  simp_rw [show ∀ x y : ℝ, 2*(x*y) = x*(2*y) by intros; ring,Finset.prod_mul_distrib]
  · ring
  · intro v
    exact primeNorm_pos v.val
  · intro v
    exact primeNorm_pos v.val

theorem weightedRawHaarMass_summable (S : Finset (FinitePrime K)) :
    Summable (weightedRawHaarMass : RawHaarIndex S → ℝ) := by
  let A : (S → ℕ) → ℝ := fun a => ∏ v : S, weightedRawDiscMass v.val (a v)
  let B : LocalExponentList K → ℝ := fun a => ∏ v : a.1, 2*weightedRawDiscMass v.val (a.2 v+2)
  have ha := (hasSum_pi_product (fun v : S => weightedRawDiscMass v.val)
    (fun v => weightedRawDiscMass_summable v.val) (fun v => weightedRawDiscMass_nonneg v.val)).summable
  have hB (a : LocalExponentList K) : 0 ≤ B a :=
    Finset.prod_nonneg fun v _ => mul_nonneg (by norm_num) (weightedRawDiscMass_nonneg v.val _)
  have hb : Summable B := by
    rw [summable_sigma_of_nonneg hB]
    have hh (T : Finset (FinitePrime K)) :
        HasSum (fun a : T → ℕ => B ⟨T,a⟩) (∏ v ∈ T, 2*weightedRawDiscTail v) := by
      have hh := hasSum_pi_product (fun v : T => fun j => 2*weightedRawDiscMass v.val (j+2))
        (fun v => ((summable_nat_add_iff 2).mpr (weightedRawDiscMass_summable v.val)).mul_left 2)
        (fun v j => mul_nonneg (by norm_num) (weightedRawDiscMass_nonneg v.val _))
      simp only [tsum_mul_left] at hh
      change HasSum _ (∏ v ∈ T.attach, 2*weightedRawDiscTail v.val) at hh
      rw [Finset.prod_attach T (fun v => 2*weightedRawDiscTail v)] at hh
      exact hh
    refine ⟨fun T => (hh T).summable,?_⟩
    simp_rw [(hh _).tsum_eq]
    exact summable_finsetProd_of_summable_nonneg
      (fun v => mul_nonneg (by norm_num) (tsum_nonneg fun j => weightedRawDiscMass_nonneg v (j+2)))
      ((weightedRawDiscTail_summable (K:=K)).mul_left 2)
  exact ha.mul_of_nonneg hb (fun a => Finset.prod_nonneg fun v _ => weightedRawDiscMass_nonneg v.val _) hB

theorem rawHaarMass_truncation (S : Finset (FinitePrime K)) (Y : ℝ) (hY : 0 < Y) :
    (∑' a : RawHaarIndex S, if Y < rawHaarNorm a then rawHaarMass a else 0) ≤
      (∑' a : RawHaarIndex S, weightedRawHaarMass a)/Y^(1/12:ℝ) := by
  have hsum := (weightedRawHaarMass_summable S).div_const (Y^(1/12:ℝ))
  have hbound (a : RawHaarIndex S) :
      (if Y < rawHaarNorm a then rawHaarMass a else 0) ≤ weightedRawHaarMass a/Y^(1/12:ℝ) := by
    rw [rawHaarMass_factor]
    by_cases h : Y < rawHaarNorm a
    · rw [ite_eq_left h,le_div_iff₀ (Real.rpow_pos_of_pos hY _),mul_comm (rawHaarMass a)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hY.le h.le (by norm_num)) (rawHaarMass_nonneg a)
    · rw [ite_eq_right h]
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (Real.rpow_nonneg (rawHaarNorm_pos a).le _) (rawHaarMass_nonneg a)
  have hnonneg (a : RawHaarIndex S) : 0 ≤ if Y < rawHaarNorm a then rawHaarMass a else 0 := by
    split <;> positivity [rawHaarMass_nonneg a]
  rw [← tsum_div_const]
  exact (Summable.of_nonneg_of_le hnonneg hbound hsum).tsum_le_tsum hbound hsum

end SelmerRank
