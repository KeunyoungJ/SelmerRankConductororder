import SelmerRank.RepresentationTorusInvariance
import SelmerRank.TraceFreeCartanDifferences
import SelmerRank.TorusScaledLocalDenominator

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localUniformizerIntPow (k : ℤ) : LocalField v :=
  algebraMap K (LocalField v) ((globalUniformizer v)^k:Kˣ)

theorem localUniformizerIntPow_value (k : ℤ) :
    localValuation v (localUniformizerIntPow v k)=WithZero.exp (-k) :=
  localValuation_uniformizer v k

theorem diagonal_weight_scaled_valuation (a : LocalIntegers v) (p q r : ℤ) (s : ℕ)
    (h : localValuation v (localUniformizerIntPow v p*localUniformizerIntPow v q*
      localUniformizerIntPow v r*(a:LocalField v))≤1) :
    localValuation v (a:LocalField v)^s*WithZero.exp (-((s:ℤ)*(p+q+r)))≤1 := by
  simp only [map_mul,localUniformizerIntPow_value] at h
  rw [← WithZero.exp_add,← WithZero.exp_add,show -p+ -q+ -r= -(p+q+r) by ring,mul_comm] at h
  have h' := pow_le_one₀ zero_le h (n:=s)
  rw [mul_pow,← WithZero.exp_nsmul,nsmul_eq_mul,show (s:ℤ)* -(p+q+r)= -((s:ℤ)*(p+q+r)) by ring] at h'
  exact h'

/-- The actual level-four diagonal denominator bound on all adjacent
ratios. The finite diagonal stabilizer input is the published
finite-stabilizer consequence in characteristic zero. -/
theorem quadricCartan_difference_bound (hStable : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C : ℚ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 20→LocalIntegers v)
      (_ha : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0)
      (p : Fin 2→ℤ) (q : Fin 4→ℤ),
      (∑ i,p i)+(∑ i,q i)=0→
      (∀ i,localValuation v (quadricDiagonalCoordinates
        (fun k=>localUniformizerIntPow v (p k),fun k=>localUniformizerIntPow v (q k))
        (fun k=>(a k:LocalField v)) i)≤1)→
      ∀ j,|(quadricCartanDifferences p q j:ℚ)|≤C*localNatOrder v (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a) := by
  obtain ⟨C,hC,h⟩ := torus_scaled_local_denominator_bound (K:=K) (quadricDiscriminantPolynomial ℤ)
    quadricIntegerWeight (quadricTorusDiscriminantStability hStable) quadricTorusWeightZero 4
  refine ⟨4*C,by positivity,?_⟩
  intro v a ha p q hdet hval j
  have hh : ∀ i,localValuation v (a i:LocalField v)^4*
      WithZero.exp (-torusWeightValue quadricIntegerWeight (quadricCartanDifferences p q) i)≤1 := by
    intro i
    rw [quadricCartan_weight p q hdet]
    exact diagonal_weight_scaled_valuation v (a i) (p (quadricTorusIndex i).1)
      (q (quadricTorusIndex i).2.1) (q (quadricTorusIndex i).2.2) 4 (hval i)
  have he := h v a ha (quadricCartanDifferences p q) hh j
  exact he.trans_eq (by ring)

/-- The real level-five tensor weights give the same bound, using
the published Pfaffian discriminant invariance and finite
diagonal stabilizer. The first tensor factor is the linear-combination
matrix and the determinant condition is det(p)*det(q)^2=1. -/
theorem pfaffianCartan_difference_bound (hStable : PfaffianFiniteDiagonalStabilizerInput)
    (hInv : FisherPfaffianDiagonalInvariantInput) :
    ∃ C : ℚ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 50→LocalIntegers v)
      (_ha : integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0) (p q : Fin 5→ℤ),
      (∑ i,p i)+2*(∑ i,q i)=0→
      (∀ i,localValuation v (pfaffianDiagonalCoordinates
        (fun k=>localUniformizerIntPow v (p k),fun k=>localUniformizerIntPow v (q k))
        (fun k=>(a k:LocalField v)) i)≤1)→
      ∀ j,|(pfaffianCartanDifferences p q j:ℚ)|≤C*localNatOrder v (integralPolynomialValue v pfaffianDiscriminantPolynomial a) := by
  obtain ⟨C,hC,h⟩ := torus_scaled_local_denominator_bound (K:=K) pfaffianDiscriminantPolynomial
    pfaffianIntegerWeight (pfaffianTorusDiscriminantStability hStable) (pfaffianTorusWeightZero hInv) 5
  refine ⟨5*C,by positivity,?_⟩
  intro v a ha p q hdet hval j
  have hh : ∀ i,localValuation v (a i:LocalField v)^5*
      WithZero.exp (-torusWeightValue pfaffianIntegerWeight (pfaffianCartanDifferences p q) i)≤1 := by
    intro i
    rw [pfaffianCartan_weight p q hdet]
    exact diagonal_weight_scaled_valuation v (a i) (p (pfaffianTorusIndex i).1)
      (q (pfaffianTorusIndex i).2.1) (q (pfaffianTorusIndex i).2.2) 5 (hval i)
  have he := h v a ha (pfaffianCartanDifferences p q) hh j
  exact he.trans_eq (by ring)

end SelmerRank
