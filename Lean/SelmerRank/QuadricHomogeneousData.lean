import SelmerRank.HomogeneousComponentLine
import SelmerRank.QuadricResultantPolynomial
import SelmerRank.HomogeneousDiscriminantScale

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Polynomial Matrix
open scoped Classical NumberField

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem quadricDiscriminant_affineLine_eq (a b : Fin 20→R) :
    mvPolynomialAffineLine a b (quadricDiscriminantPolynomial R)=
      quadricDiscriminant (fun i=>C (a i)*X+C (b i)) := by
  rw [quadricDiscriminantPolynomial,quadricDiscriminant_map]
  congr 1
  funext i
  simp [mvPolynomialAffineLine]

theorem quadricDiscriminantPolynomial_homogeneous :
    (quadricDiscriminantPolynomial R).IsHomogeneous 24 := by
  apply homogeneous_of_full_line_top
  rw [quadricDiscriminantPolynomial_map,quadricDiscriminant_affineLine_eq]
  let a : Fin 20→MvPolynomial (Fin 20) R := MvPolynomial.X
  let y : Fin 20→(MvPolynomial (Fin 20) R)[X] := fun i=>C (a i)*X+C 0
  change (quadricDiscriminant y).coeff 24=quadricDiscriminant a
  have hy (i : Fin 20) : PolynomialDegreeTop 1 (y i) (a i) := PolynomialDegreeTop.linear _ _
  have ht : PolynomialDegreeTop 24 (quadricDiscriminant y) (quadricDiscriminant a) := by
    apply quadricDiscriminant_degreeTop
    · intro i j
      change PolynomialDegreeTop 1 ((quadricCoordinates y).1 i j) _
      fin_cases i <;> fin_cases j <;> exact hy _
    · intro i j
      change PolynomialDegreeTop 1 ((quadricCoordinates y).2 i j) _
      fin_cases i <;> fin_cases j <;> exact hy _
  exact ht.2

def quadricDiscriminantData : HomogeneousDiscriminant 19 24 where
  polynomial := quadricDiscriminantPolynomial ℤ
  homogeneous := quadricDiscriminantPolynomial_homogeneous
  direction := quadricDiscriminantDirection ℤ
  direction_zero := rfl
  leading_ne_zero := by
    rw [quadricDiscriminantPolynomial_eval,quadricDirection_discriminant_int]
    decide
  base := fun i=>quadricSquarefreeBase ℤ i.succ
  resultant_ne_zero := by
    have h : Fin.cons 0 (fun i : Fin 19=>quadricSquarefreeBase ℤ i.succ)=quadricSquarefreeBase ℤ := by
      funext i
      cases i using Fin.cases <;> rfl
    dsimp only
    rw [h,quadricDiscriminant_affineLine_eq]
    exact quadricSquarefreeIntegerResultant_ne_zero

theorem quadricDiscriminantData_eval (x : Fin 20→R) :
    quadricDiscriminantData.eval x=quadricDiscriminant x := by
  unfold HomogeneousDiscriminant.eval HomogeneousDiscriminant.poly quadricDiscriminantData
  rw [quadricDiscriminantPolynomial_map,quadricDiscriminantPolynomial_eval]

def quadricDeltaStarData : HomogeneousDiscriminant 19 24 :=
  quadricDiscriminantData.scale 314928 (by decide)

theorem quadricDeltaStarData_eval (x : Fin 20→R) :
    quadricDeltaStarData.eval x=314928*quadricDiscriminant x := by
  rw [quadricDeltaStarData,HomogeneousDiscriminant.scale_eval,quadricDiscriminantData_eval]
  norm_num

end SelmerRank
