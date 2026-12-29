import SelmerRank.TorusLocalDenominator

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A fixed common denominator in the integral weight table changes
only the constant in the Cartan bound. -/
theorem torus_scaled_local_denominator_bound (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ)
    (hStable : TorusDiscriminantStability P w) (hzero : TorusWeightZero P w)
    (s : ℕ) {K : Type} [Field K] [NumberField K] :
    ∃ C : ℚ,0<C ∧ ∀ (v : FinitePrime K) (a : ι→LocalIntegers v)
      (_ha : integralPolynomialValue v P a≠0) (l : κ→ℤ),
      (∀ i,localValuation v (a i:LocalField v)^s*WithZero.exp (-torusWeightValue w l i)≤1)→
      ∀ j,|(l j:ℚ)|≤C*(s*localNatOrder v (integralPolynomialValue v P a)) := by
  obtain ⟨C,hC,hC'⟩ := monomialWeight_uniform_bound P w hStable hzero
  refine ⟨C,hC,?_⟩
  intro v a ha l hval
  let ν := localNatOrder v (integralPolynomialValue v P a)
  obtain ⟨m,hm,h⟩ := exists_supported_monomial_low_order v P a ha
  have hweights : ∀ i∈m.support,-((s*ν:ℕ):ℤ)≤torusWeightValue w l i := by
    intro i hi
    have hp : residueThreshold ν^s≤localValuation v (a i:LocalField v)^s :=
      pow_le_pow_left' (h i hi) _
    rw [residueThreshold_pow] at hp
    have hh := (mul_le_mul' hp (le_rfl : WithZero.exp (-torusWeightValue w l i)≤
      WithZero.exp (-torusWeightValue w l i))).trans (hval i)
    rw [residueThreshold,← WithZero.exp_add,← WithZero.exp_zero,WithZero.exp_le_exp] at hh
    omega
  simpa only [Nat.cast_mul] using hC' m hm l (s*ν) hweights

end SelmerRank
