import SelmerRank.TernaryCubicSquarefreeWitness
import SelmerRank.HomogeneousDiscriminantSeries

set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open scoped Classical NumberField

namespace SelmerRank

theorem ternaryCubicWitness_degree : ternaryCubicWitnessPolynomial.natDegree=12 := by
  unfold ternaryCubicWitnessPolynomial
  compute_degree!

theorem ternaryCubicWitness_leading : ternaryCubicWitnessPolynomial.leadingCoeff=272097792 := by
  rw [← coeff_natDegree,ternaryCubicWitness_degree]
  norm_num [ternaryCubicWitnessPolynomial,coeff_add,coeff_C_mul_X_pow,coeff_X_pow,coeff_X]

theorem ternaryCubicWitness_resultant_ne_zero :
    (polynomialSylvester 12 11 (mvPolynomialAffineLine ternaryCubicDirection (Fin.cons 0 ternaryCubicTransverseBase)
      ternaryCubicDiscriminantPolynomial)
      (mvPolynomialAffineLine ternaryCubicDirection (Fin.cons 0 ternaryCubicTransverseBase)
        ternaryCubicDiscriminantPolynomial).derivative).det≠0 := by
  rw [ternaryCubicWitness_line]
  let : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  let φ := Int.castRingHom (ZMod 101)
  let P := ternaryCubicWitnessPolynomial
  let p := P.map φ
  have hcop : IsCoprime p p.derivative := by
    refine ⟨ternaryCubicWitnessU.map φ,ternaryCubicWitnessV.map φ,?_⟩
    have h := congrArg (Polynomial.mapRingHom φ) ternaryCubicWitness_bezout
    rw [map_add,map_mul,map_mul] at h
    change ternaryCubicWitnessU.map φ*p+ternaryCubicWitnessV.map φ*P.derivative.map φ=_ at h
    rw [← Polynomial.derivative_map] at h
    rw [h,map_add,map_mul,map_one,map_ofNat]
    have hz : (101:(ZMod 101)[X])=0 := by rw [← Polynomial.C_ofNat]; exact Polynomial.C_eq_zero.mpr (by decide)
    rw [hz,zero_mul,add_zero]
  have hlead : φ P.leadingCoeff≠0 := by rw [ternaryCubicWitness_leading]; decide
  have hp : p.natDegree=12 := by rw [natDegree_map_of_leadingCoeff_ne_zero _ hlead]; exact ternaryCubicWitness_degree
  have hq : p.derivative.natDegree=11 := by
    have he : p.derivative.coeff 11≠0 := by
      rw [coeff_derivative,show 11+1=12 by decide,← hp,coeff_natDegree,
        show p.leadingCoeff=φ P.leadingCoeff from leadingCoeff_map_of_leadingCoeff_ne_zero φ hlead,
        ternaryCubicWitness_leading]
      decide
    exact le_antisymm ((natDegree_derivative_le p).trans_eq (by rw [hp])) (le_natDegree_of_ne_zero he)
  have hd := polynomialSylvester_det_ne_zero_of_isCoprime 12 11 (by decide) (by decide) p p.derivative hp hq hcop
  intro hz
  have hh := congrArg φ hz
  change φ ((polynomialSylvester 12 11 P P.derivative).det)=φ 0 at hh
  rw [φ.map_det] at hh
  change ((polynomialSylvester 12 11 P P.derivative).map φ).det=φ 0 at hh
  rw [polynomialSylvester_map,← Polynomial.derivative_map,φ.map_zero] at hh
  exact hd hh

/-- The actual ten-coordinate ternary cubic discriminant and its
verified squarefree affine line. -/
def ternaryCubicDiscriminantData : HomogeneousDiscriminant 9 12 where
  polynomial := ternaryCubicDiscriminantPolynomial
  homogeneous := ternaryCubicDiscriminantPolynomial_homogeneous
  direction := ternaryCubicDirection
  direction_zero := rfl
  leading_ne_zero := by
    rw [← MvPolynomial.map_id ternaryCubicDiscriminantPolynomial,
      show RingHom.id ℤ=Int.castRingHom ℤ from Subsingleton.elim _ _,
      ternaryCubicDiscriminantPolynomial_eval,ternaryCubicDirection_discriminant]
    decide
  base := ternaryCubicTransverseBase
  resultant_ne_zero := ternaryCubicWitness_resultant_ne_zero

theorem ternaryCubicDiscriminantData_eval {R : Type} [CommRing R] (a : Fin 10→R) :
    ternaryCubicDiscriminantData.eval a=ternaryCubicDiscriminant a :=
  ternaryCubicDiscriminantPolynomial_eval a

variable {K : Type} [Field K] [NumberField K]

theorem ternaryCubicBadIdealSeries_summable :
    Summable (fun I : NonzeroIntegralIdeal K=>(I.val.absNorm:ℝ)^(1/48:ℝ)*
      representationIdealMass ternaryCubicDiscriminantData.badMass I) := by
  exact_mod_cast ternaryCubicDiscriminantData.badIdealSeries_summable (K:=K) (by decide) (by decide)

end SelmerRank
