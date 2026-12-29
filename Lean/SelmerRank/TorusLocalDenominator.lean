import SelmerRank.TorusWeightQuantitative
import SelmerRank.LocalPolynomialMonomialSupport

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The common torus denominator argument, with constants obtained
from rational left inverses of the finitely many monomial weight
matrices. A locally integral arrival gives the stated valuation
condition for each actual coordinate. -/
theorem torus_local_denominator_bound (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ)
    (hStable : TorusDiscriminantStability P w) (hzero : TorusWeightZero P w)
    {K : Type} [Field K] [NumberField K] :
    ∃ C : ℚ,0<C ∧ ∀ (v : FinitePrime K) (a : ι→LocalIntegers v)
      (_ha : integralPolynomialValue v P a≠0) (l : κ→ℤ),
      (∀ i,localValuation v (a i:LocalField v)*WithZero.exp (-torusWeightValue w l i)≤1)→
      let ν := localNatOrder v (integralPolynomialValue v P a)
      (∀ j,|(l j:ℚ)|≤C*ν) ∧ (∀ i,|(torusWeightValue w l i:ℚ)|≤C*ν) := by
  obtain ⟨C,hC,hC'⟩ := monomialWeight_uniform_bound P w hStable hzero
  let A : ℚ := ∑ i : ι,∑ j : κ,|(w i j:ℚ)|
  have hA : 0≤A := Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>abs_nonneg _
  refine ⟨(1+A)*C,by positivity,?_⟩
  intro v a ha l hval
  let ν := localNatOrder v (integralPolynomialValue v P a)
  obtain ⟨m,hm,h⟩ := exists_supported_monomial_low_order v P a ha
  have hweights : ∀ i∈m.support,-(ν:ℤ)≤torusWeightValue w l i := by
    intro i hi
    have h' := (mul_le_mul' (h i hi) (le_rfl : WithZero.exp (-torusWeightValue w l i)≤
      WithZero.exp (-torusWeightValue w l i))).trans (hval i)
    rw [residueThreshold,← WithZero.exp_add,← WithZero.exp_zero,WithZero.exp_le_exp] at h'
    omega
  have hk := hC' m hm l ν hweights
  have hcν : 0≤C*(ν:ℚ) := by positivity
  have hb : C*(ν:ℚ)≤(1+A)*C*ν := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left hcν (by linarith)
  constructor
  · intro j
    exact (hk j).trans hb
  · intro i
    rw [torusWeightValue,Int.cast_sum]
    simp only [Int.cast_mul]
    have hsum : ∑ j : κ,|(w i j:ℚ)|≤A :=
      Finset.single_le_sum (f:=fun k : ι=>∑ j : κ,|(w k j:ℚ)|) (fun k _=>Finset.sum_nonneg fun j _=>abs_nonneg _) (Finset.mem_univ i)
    calc
      _ ≤ ∑ j : κ,|(w i j:ℚ)*(l j:ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : κ,|(w i j:ℚ)| * (C*ν) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
      _ = (∑ j : κ,|(w i j:ℚ)|)*(C*ν) := by rw [Finset.sum_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsum.trans (le_add_of_nonneg_left zero_le_one)) hcν

end SelmerRank
