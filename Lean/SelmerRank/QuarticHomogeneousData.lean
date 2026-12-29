import SelmerRank.HomogeneousComponentLine
import SelmerRank.QuadricDiscriminantDegreeTop
import SelmerRank.QuarticDiscriminantLine
import SelmerRank.HomogeneousDiscriminantScale
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Polynomial Matrix
open scoped Classical NumberField

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

def quarticDiscriminantPolynomial (R : Type) [CommRing R] : MvPolynomial (Fin 5) R :=
  (BinaryQuartic.ofCoeffs MvPolynomial.X).discInvariant

theorem quarticDiscriminantPolynomial_eval (x : Fin 5→R) :
    MvPolynomial.eval x (quarticDiscriminantPolynomial R)=(BinaryQuartic.ofCoeffs x).discInvariant := by
  rw [quarticDiscriminantPolynomial,← BinaryQuartic.map_discInvariant]
  simp [BinaryQuartic.map,BinaryQuartic.ofCoeffs]

theorem quarticDiscriminantPolynomial_map (φ : R→+*S) :
    MvPolynomial.map φ (quarticDiscriminantPolynomial R)=quarticDiscriminantPolynomial S := by
  rw [quarticDiscriminantPolynomial,← BinaryQuartic.map_discInvariant,quarticDiscriminantPolynomial]
  simp [BinaryQuartic.map,BinaryQuartic.ofCoeffs]

theorem quarticDiscriminant_affineLine_eq (a b : Fin 5→R) :
    mvPolynomialAffineLine a b (quarticDiscriminantPolynomial R)=
      (BinaryQuartic.ofCoeffs (fun i=>C (a i)*X+C (b i))).discInvariant := by
  rw [quarticDiscriminantPolynomial,← BinaryQuartic.map_discInvariant]
  simp [BinaryQuartic.map,BinaryQuartic.ofCoeffs,mvPolynomialAffineLine]

theorem quarticDiscriminantPolynomial_homogeneous :
    (quarticDiscriminantPolynomial R).IsHomogeneous 6 := by
  apply homogeneous_of_full_line_top
  rw [quarticDiscriminantPolynomial_map,quarticDiscriminant_affineLine_eq]
  let a : Fin 5→MvPolynomial (Fin 5) R := MvPolynomial.X
  let y : Fin 5→(MvPolynomial (Fin 5) R)[X] := fun i=>C (a i)*X+C 0
  change ((BinaryQuartic.ofCoeffs y).discInvariant).coeff 6=(BinaryQuartic.ofCoeffs a).discInvariant
  have h : QuarticDegreeTop 1 (BinaryQuartic.ofCoeffs y) (BinaryQuartic.ofCoeffs a) := by
    intro i
    fin_cases i <;> exact PolynomialDegreeTop.linear _ _
  exact h.disc.2

def quarticDiscriminantDirection : Fin 5→ℤ := ![1,0,0,0,1]

def quarticDiscriminantBase : Fin 4→ℤ := ![1,1,1,1]

def quarticWitnessPolynomial : ℤ[X] :=
  C 6912*X^6+C 20736*X^5+C 12096*X^4-C 2592*X^3-C 324*X^2+C 1296*X-C 432

theorem quarticWitness_line :
    mvPolynomialAffineLine quarticDiscriminantDirection (Fin.cons 0 quarticDiscriminantBase)
      (quarticDiscriminantPolynomial ℤ)=quarticWitnessPolynomial := by
  rw [quarticDiscriminant_affineLine_eq]
  have h : BinaryQuartic.ofCoeffs (fun i=>C (quarticDiscriminantDirection i)*X+
      C (Fin.cons (α:=fun _=>ℤ) 0 quarticDiscriminantBase i))=BinaryQuartic.mk X (C 1) (C 1) (C 1) (X+C 1) := by
    apply BinaryQuartic.eq_of_coeff_eq <;> simp [BinaryQuartic.ofCoeffs,quarticDiscriminantDirection,quarticDiscriminantBase]
  rw [h]
  change quarticDiscLine (1:ℤ) 1 1 1=_
  rw [quarticDiscLine_expansion]
  norm_num [quarticWitnessPolynomial]
  ring

def quarticWitnessU : ℤ[X] := -C 18*X^4+C 20*X^3+X^2+C 37*X-C 26
def quarticWitnessV : ℤ[X] := C 3*X^5+C 15*X^4+C 13*X^3+C 19*X^2+C 31*X+C 19
def quarticWitnessW : ℤ[X] :=
  C 6912*X^9+C 24192*X^8+C 33696*X^7+C 42768*X^6+C 46440*X^5+
    C 29268*X^4+C 7236*X^3-C 864*X^2-C 216*X+C 355

theorem quarticWitness_bezout :
    quarticWitnessU*quarticWitnessPolynomial+quarticWitnessV*quarticWitnessPolynomial.derivative=
      1+101*quarticWitnessW := by
  simp only [quarticWitnessU,quarticWitnessV,quarticWitnessW,quarticWitnessPolynomial,
    derivative_add,derivative_sub,derivative_mul,derivative_C,derivative_X_pow,derivative_X]
  norm_num
  ring

theorem quarticWitness_degree : quarticWitnessPolynomial.natDegree=6 := by
  unfold quarticWitnessPolynomial
  compute_degree!

theorem quarticWitness_leading : quarticWitnessPolynomial.leadingCoeff=6912 := by
  rw [← coeff_natDegree,quarticWitness_degree]
  norm_num [quarticWitnessPolynomial,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow,coeff_X]

theorem quarticWitness_resultant_ne_zero :
    (polynomialSylvester 6 5 (mvPolynomialAffineLine quarticDiscriminantDirection
      (Fin.cons 0 quarticDiscriminantBase) (quarticDiscriminantPolynomial ℤ))
      (mvPolynomialAffineLine quarticDiscriminantDirection
        (Fin.cons 0 quarticDiscriminantBase) (quarticDiscriminantPolynomial ℤ)).derivative).det≠0 := by
  rw [quarticWitness_line]
  let : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  let φ := Int.castRingHom (ZMod 101)
  let P := quarticWitnessPolynomial
  let p := P.map φ
  have hcop : IsCoprime p p.derivative := by
    refine ⟨quarticWitnessU.map φ,quarticWitnessV.map φ,?_⟩
    have h := congrArg (Polynomial.mapRingHom φ) quarticWitness_bezout
    rw [map_add,map_mul,map_mul] at h
    change quarticWitnessU.map φ*p+quarticWitnessV.map φ*P.derivative.map φ=_ at h
    rw [← Polynomial.derivative_map] at h
    rw [h,map_add,map_mul,map_one,map_ofNat]
    have hz : (101:(ZMod 101)[X])=0 := by rw [← Polynomial.C_ofNat]; exact Polynomial.C_eq_zero.mpr (by decide)
    rw [hz,zero_mul,add_zero]
  have hlead : φ P.leadingCoeff≠0 := by rw [quarticWitness_leading]; decide
  have hp : p.natDegree=6 := by rw [natDegree_map_of_leadingCoeff_ne_zero _ hlead]; exact quarticWitness_degree
  have hq : p.derivative.natDegree=5 := by
    have he : p.derivative.coeff 5≠0 := by
      rw [coeff_derivative,show 5+1=6 by decide,← hp,coeff_natDegree,
        show p.leadingCoeff=φ P.leadingCoeff from leadingCoeff_map_of_leadingCoeff_ne_zero φ hlead,
        quarticWitness_leading]
      decide
    exact le_antisymm ((natDegree_derivative_le p).trans_eq (by rw [hp])) (le_natDegree_of_ne_zero he)
  have hd := polynomialSylvester_det_ne_zero_of_isCoprime 6 5 (by decide) (by decide) p p.derivative hp hq hcop
  intro hz
  have hh := congrArg φ hz
  change φ ((polynomialSylvester 6 5 P P.derivative).det)=φ 0 at hh
  rw [φ.map_det] at hh
  change ((polynomialSylvester 6 5 P P.derivative).map φ).det=φ 0 at hh
  rw [polynomialSylvester_map,← Polynomial.derivative_map,φ.map_zero] at hh
  exact hd hh

def quarticDiscriminantData : HomogeneousDiscriminant 4 6 where
  polynomial := quarticDiscriminantPolynomial ℤ
  homogeneous := quarticDiscriminantPolynomial_homogeneous
  direction := quarticDiscriminantDirection
  direction_zero := rfl
  leading_ne_zero := by
    rw [quarticDiscriminantPolynomial_eval]
    decide
  base := quarticDiscriminantBase
  resultant_ne_zero := quarticWitness_resultant_ne_zero

theorem quarticDiscriminantData_eval (x : Fin 5→R) :
    quarticDiscriminantData.eval x=(BinaryQuartic.ofCoeffs x).discInvariant := by
  unfold HomogeneousDiscriminant.eval HomogeneousDiscriminant.poly quarticDiscriminantData
  rw [quarticDiscriminantPolynomial_map,quarticDiscriminantPolynomial_eval]

def quarticDeltaStarData : HomogeneousDiscriminant 4 6 :=
  quarticDiscriminantData.scale 314928 (by decide)

theorem quarticDeltaStarData_eval (x : Fin 5→R) :
    quarticDeltaStarData.eval x=314928*(BinaryQuartic.ofCoeffs x).discInvariant := by
  rw [quarticDeltaStarData,HomogeneousDiscriminant.scale_eval,quarticDiscriminantData_eval]
  norm_num

end SelmerRank
