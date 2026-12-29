import SelmerRank.LocalOrdersDensity

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {ι : Type} [Fintype ι]

def integralPolynomialValue (P : MvPolynomial ι ℤ) (a : ι→LocalIntegers v) : LocalIntegers v :=
  MvPolynomial.eval₂ (Int.castRingHom (LocalIntegers v)) a P

/-- Some monomial contributing to a nonzero integral polynomial
value has all its variable factors of order at most the order of
the polynomial value. This uses the ultrametric inequality and
works at every finite place. -/
theorem exists_supported_monomial_low_order (P : MvPolynomial ι ℤ) (a : ι→LocalIntegers v)
    (ha : integralPolynomialValue v P a≠0) :
    let ν := localNatOrder v (integralPolynomialValue v P a)
    ∃ m∈P.support,∀ i∈m.support,residueThreshold ν≤localValuation v (a i:LocalField v) := by
  let ν := localNatOrder v (integralPolynomialValue v P a)
  have hval := localNatOrder_val v (integralPolynomialValue v P a) ha
  change ∃ m∈P.support,∀ i∈m.support,residueThreshold ν≤localValuation v (a i:LocalField v)
  by_contra! hn
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom (LocalIntegers v)) a
  let term := fun m : ι→₀ℕ=>(P.coeff m:LocalField v)*∏ i∈m.support,(a i:LocalField v)^(m i)
  have hsum : (integralPolynomialValue v P a:LocalField v)=∑ m∈P.support,term m := by
    change (LocalIntegers v).subtype (φ P)=_
    nth_rw 1 [MvPolynomial.as_sum P]
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [φ,MvPolynomial.eval₂Hom_monomial,Finsupp.prod,map_mul,map_prod,map_pow]
    rfl
  have hsmall : ∀ m∈P.support,localValuation v (term m)<residueThreshold ν := by
    intro m hm
    obtain ⟨i,hi,hlt⟩ := hn m hm
    have hcoef : localValuation v (P.coeff m:LocalField v)≤1 := by
      change localValuation v (↑(P.coeff m:LocalIntegers v):LocalField v)≤1
      exact ((P.coeff m:LocalIntegers v)).property
    have hα (j : ι) : localValuation v (a j:LocalField v)≤1 := (a j).property
    have hp (j : ι) : localValuation v (a j:LocalField v)^(m j)≤1 := pow_le_one₀ zero_le (hα j)
    have hmi : 1≤m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    dsimp only [term]
    rw [map_mul,map_prod]
    simp_rw [map_pow]
    calc
      _ ≤ ∏ j∈m.support,localValuation v (a j:LocalField v)^(m j) :=
        mul_le_of_le_one_left zero_le hcoef
      _ ≤ localValuation v (a i:LocalField v)^(m i) := by
        simpa only [Finset.prod_singleton] using
          Finset.prod_le_prod_of_subset_of_le_one (f:=fun j=>localValuation v (a j:LocalField v)^(m j))
            (Finset.singleton_subset_iff.mpr hi) (fun j _ _=>hp j)
      _ ≤ localValuation v (a i:LocalField v) := by
        simpa only [pow_one] using pow_le_pow_of_le_one zero_le (hα i) hmi
      _ < _ := hlt
  have h := (localValuation v).map_sum_lt (show residueThreshold ν≠0 from WithZero.exp_ne_zero) hsmall
  rw [← hsum,hval] at h
  exact (lt_irrefl _) h

end SelmerRank
