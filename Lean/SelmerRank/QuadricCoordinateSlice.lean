import SelmerRank.QuadricDeepMass
import SelmerRank.MvPolynomialCoordinateSlice

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def quadricPolynomialSlice (i : Fin 20) (x : Fin 20 → R) : R[X] :=
  mvPolynomialCoordinateSlice i x (quadricDiscriminantPolynomial R)

def quadricGradient (i : Fin 20) (x : Fin 20 → R) : R :=
  MvPolynomial.eval x (MvPolynomial.pderiv i (quadricDiscriminantPolynomial R))

theorem quadricPolynomialSlice_eval (i : Fin 20) (x : Fin 20 → R) (t : R) :
    (quadricPolynomialSlice i x).eval t=quadricDiscriminant (Function.update x i t) := by
  rw [quadricPolynomialSlice,mvPolynomialCoordinateSlice_eval]
  exact quadricDiscriminantPolynomial_eval _

theorem quadricPolynomialSlice_derivative (i : Fin 20) (x : Fin 20 → R) (t : R) :
    (quadricPolynomialSlice i x).derivative.eval t=quadricGradient i (Function.update x i t) := by
  exact mvPolynomialCoordinateSlice_derivative_eval i x (quadricDiscriminantPolynomial R) t

theorem quadricPolynomialSlice_degree_le (i : Fin 20) (x : Fin 20 → R) :
    (quadricPolynomialSlice i x).natDegree≤24 := by
  let a : Fin 20 → R := fun j=>if j=i then 1 else 0
  let b : Fin 20 → R := Function.update x i 0
  let y : Fin 20 → R[X] := fun j=>C (a j)*X+C (b j)
  have hy : (fun j=>mvPolynomialCoordinateSlice i x (MvPolynomial.X j))=y := by
    funext j
    by_cases h : j=i
    · subst j; simp [mvPolynomialCoordinateSlice,y,a,b]
    · simp [mvPolynomialCoordinateSlice,y,a,b,h]
  have he : quadricPolynomialSlice i x=quadricDiscriminant y := by
    rw [quadricPolynomialSlice,quadricDiscriminantPolynomial,quadricDiscriminant_map,hy]
  rw [he]
  apply (quadricDiscriminant_degreeTop (quadricCoordinates y).1 (quadricCoordinates y).2
    (quadricCoordinates a).1 (quadricCoordinates a).2 ?_ ?_).1
  · intro k l
    fin_cases k <;> fin_cases l <;> exact PolynomialDegreeTop.linear _ _
  · intro k l
    fin_cases k <;> fin_cases l <;> exact PolynomialDegreeTop.linear _ _

end SelmerRank
