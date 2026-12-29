import SelmerRank.ShortDivisionDegrees

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)

def shortPsi5 (x : F) : F := 32*(shortRhs W x)^2*shortPsi4Factor W x-(shortPsi3 W x)^3
def shortPhi5 (x : F) : F :=
  x*(shortPsi5 W x)^2-8*shortRhs W x*shortPsi4Factor W x*shortPsi3 W x*
    (shortPsi5 W x-4*(shortPsi4Factor W x)^2)

def shortPsi5Poly : F[X] := 32*(shortRhsPoly W)^2*shortPsi4FactorPoly W-(shortPsi3Poly W)^3
def shortPhi5Poly : F[X] :=
  X*(shortPsi5Poly W)^2-8*shortRhsPoly W*shortPsi4FactorPoly W*shortPsi3Poly W*
    (shortPsi5Poly W-4*(shortPsi4FactorPoly W)^2)

omit [CharZero F] in
theorem shortPsi5Poly_eval (x : F) : (shortPsi5Poly W).eval x=shortPsi5 W x := by
  simp [shortPsi5Poly,shortPsi5,shortRhsPoly_eval,shortPsi4FactorPoly_eval,shortPsi3Poly_eval]

omit [CharZero F] in
theorem shortPhi5Poly_eval (x : F) : (shortPhi5Poly W).eval x=shortPhi5 W x := by
  simp [shortPhi5Poly,shortPhi5,shortPsi5Poly_eval,shortRhsPoly_eval,shortPsi4FactorPoly_eval,shortPsi3Poly_eval]

theorem shortPsi5Poly_top : PolynomialDegreeTop 12 (shortPsi5Poly W) 5 := by
  have h₁ := (((shortRhsPoly_top W).pow 2).C_mul 32).mul (shortPsi4FactorPoly_top W)
  have h₂ := (shortPsi3Poly_top W).pow 3
  convert h₁.sub h₂ using 1
  · rfl
  · norm_num

theorem shortPsi5Poly_degree : (shortPsi5Poly W).natDegree=12 :=
  ((shortPsi5Poly_top W).degree_leading (by norm_num)).1

theorem shortPhi5Poly_top : PolynomialDegreeTop 25 (shortPhi5Poly W) 1 := by
  have hX : PolynomialDegreeTop 1 (X:F[X]) 1 := ⟨natDegree_X_le,coeff_X_one⟩
  have h₁ := hX.mul ((shortPsi5Poly_top W).pow 2)
  have h₃ := (shortPsi5Poly_top W).sub (((shortPsi4FactorPoly_top W).pow 2).C_mul 4)
  have h₂ := ((((shortRhsPoly_top W).C_mul 8).mul (shortPsi4FactorPoly_top W)).mul
    (shortPsi3Poly_top W)).mul h₃
  convert h₁.sub h₂ using 1
  · rfl
  · norm_num

def shortFiveEquation (x : F) : F[X] := shortPhi5Poly W-C x*(shortPsi5Poly W)^2

theorem shortFiveEquation_degree (x : F) : (shortFiveEquation W x).natDegree=25 := by
  have h₁ := (shortPhi5Poly_top W).degree_leading one_ne_zero
  have h₂ := (((shortPsi5Poly_top W).pow 2).C_mul x).1
  unfold shortFiveEquation
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h₁.1]; omega),h₁.1]

omit [CharZero F] in
theorem shortFiveEquation_eval (x u : F) :
    (shortFiveEquation W x).eval u=shortPhi5 W u-x*(shortPsi5 W u)^2 := by
  simp [shortFiveEquation,shortPhi5Poly_eval,shortPsi5Poly_eval]

variable [W.IsShortNF] [W.IsElliptic]

omit [CharZero F] in
theorem shortPsi5_ne_zero_of_rhs_zero (x : F) (hg : shortRhs W x=0) :
    shortPsi5 W x≠0 := by
  unfold shortPsi5
  simp only [hg,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,zero_sub,neg_ne_zero]
  exact pow_ne_zero _ (shortPsi3_ne_zero_of_rhs_zero W x hg)

theorem shortPsi5_ne_zero_of_psi3_zero (x : F) (hp : shortPsi3 W x=0) :
    shortPsi5 W x≠0 := by
  have hg := shortPsi3_zero_rhs_ne_zero W x hp
  have ht : shortPsi4Factor W x≠0 := by
    rw [shortPsi4Factor,hp,mul_zero,zero_sub,neg_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hg)
  unfold shortPsi5
  rw [hp,zero_pow (by decide : (3:ℕ)≠0),sub_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hg)) ht

theorem shortPsi5_root_factors_nonzero (x : F) (hq : shortPsi5 W x=0) :
    shortRhs W x≠0 ∧ shortPsi3 W x≠0 ∧ shortPsi4Factor W x≠0 := by
  have hg : shortRhs W x≠0 := fun h=>shortPsi5_ne_zero_of_rhs_zero W x h hq
  have hp : shortPsi3 W x≠0 := fun h=>shortPsi5_ne_zero_of_psi3_zero W x h hq
  refine ⟨hg,hp,?_⟩
  intro ht
  unfold shortPsi5 at hq
  rw [ht,mul_zero,zero_sub,neg_eq_zero] at hq
  exact hp ((pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp hq)

theorem shortPhi5_ne_zero_of_psi_zero (x : F) (hq : shortPsi5 W x=0) :
    shortPhi5 W x≠0 := by
  obtain ⟨hg,hp,ht⟩ := shortPsi5_root_factors_nonzero W x hq
  unfold shortPhi5
  rw [hq,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub,zero_sub,neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg) ht) hp)
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)))

end SelmerRank
