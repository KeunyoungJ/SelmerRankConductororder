import SelmerRank.ShortDivisionPolynomials
import SelmerRank.PolynomialDegreeTop
import Mathlib.FieldTheory.Separable

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)

omit [CharZero F] in
theorem shortRhsPoly_top : PolynomialDegreeTop 3 (shortRhsPoly W) 1 := by
  refine ⟨?_,?_⟩
  · unfold shortRhsPoly
    compute_degree!
  · simp [shortRhsPoly,coeff_add,coeff_X_pow]

theorem shortPsi3Poly_top : PolynomialDegreeTop 4 (shortPsi3Poly W) 3 := by
  refine ⟨(shortPsi3Poly_degree W).le,?_⟩
  simp only [shortPsi3Poly,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C]
  norm_num

omit [CharZero F] in
theorem shortPsi4FactorPoly_top : PolynomialDegreeTop 6 (shortPsi4FactorPoly W) 1 := by
  refine ⟨?_,?_⟩
  · unfold shortPsi4FactorPoly
    compute_degree!
  · simp only [shortPsi4FactorPoly,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow,coeff_C]
    norm_num

theorem shortPhi3Poly_top : PolynomialDegreeTop 9 (shortPhi3Poly W) 1 := by
  have hX : PolynomialDegreeTop 1 (X:F[X]) 1 := ⟨natDegree_X_le,coeff_X_one⟩
  have h₁ := hX.mul ((shortPsi3Poly_top W).pow 2)
  have h₂ := ((shortRhsPoly_top W).mul (shortPsi4FactorPoly_top W)).C_mul 8
  change PolynomialDegreeTop 9 (X*(shortPsi3Poly W)^2) (1*3^2) at h₁
  change PolynomialDegreeTop 9 (C 8*(shortRhsPoly W*shortPsi4FactorPoly W)) (8*(1*1)) at h₂
  convert h₁.sub h₂ using 1
  · simp only [shortPhi3Poly,Polynomial.C_ofNat]
    ring
  · norm_num

def shortTripleEquation (x : F) : F[X] := shortPhi3Poly W-C x*(shortPsi3Poly W)^2

theorem shortTripleEquation_degree (x : F) : (shortTripleEquation W x).natDegree=9 := by
  have h₁ := (shortPhi3Poly_top W).degree_leading one_ne_zero
  have h₂ := (((shortPsi3Poly_top W).pow 2).C_mul x).1
  unfold shortTripleEquation
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h₁.1]; omega),h₁.1]

omit [CharZero F] in
theorem shortTripleEquation_eval (x u : F) :
    (shortTripleEquation W x).eval u=shortPhi3 W u-x*(shortPsi3 W u)^2 := by
  simp [shortTripleEquation,shortPhi3Poly_eval,shortPsi3Poly_eval]

omit [CharZero F] in
/-- A polynomial over an algebraically closed field whose derivative
is nonzero at every root has exactly its degree distinct roots. -/
theorem polynomial_distinct_roots_card [IsAlgClosed F] (P : F[X]) (hP : P≠0)
    (hderiv : ∀ x, P.eval x=0 → P.derivative.eval x≠0) :
    P.roots.toFinset.card=P.natDegree := by
  have hnd : P.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    rw [Polynomial.count_roots]
    by_contra h
    push Not at h
    obtain ⟨h₁,h₂⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP).mp h
    exact hderiv x h₁ h₂
  rw [Multiset.toFinset_card_of_nodup hnd,(IsAlgClosed.splits P).natDegree_eq_card_roots]

theorem shortPsi3Poly_roots_card [IsAlgClosed F] [W.IsShortNF] [W.IsElliptic] :
    (shortPsi3Poly W).roots.toFinset.card=4 := by
  have hdeg := shortPsi3Poly_degree W
  have hP : shortPsi3Poly W≠0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hdeg]; decide)
  rw [polynomial_distinct_roots_card _ hP,hdeg]
  intro x hx
  rw [shortPsi3Poly_eval] at hx
  rw [shortPsi3Poly_derivative,Polynomial.eval_mul,Polynomial.eval_ofNat,shortRhsPoly_eval]
  exact mul_ne_zero (by norm_num) (shortPsi3_zero_rhs_ne_zero W x hx)

end SelmerRank
