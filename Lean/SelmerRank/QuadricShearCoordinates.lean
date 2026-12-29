import SelmerRank.QuadricResultantPolynomial

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def quadricTransverseCoordinates (x : Fin 20 → R) : Fin 19 → R :=
  fun i=>x i.succ-quadricDiscriminantDirection R i.succ*x 0

theorem quadricTransverseCoordinates_decomposition (x : Fin 20 → R) :
    x = fun i=>quadricDiscriminantDirection R i*x 0+
      Fin.cons (α:=fun _=>R) 0 (quadricTransverseCoordinates x) i := by
  funext i
  cases i using Fin.cases with
  | zero => simp [quadricDiscriminantDirection]
  | succ i =>
    change x i.succ=quadricDiscriminantDirection R i.succ*x 0+
      (x i.succ-quadricDiscriminantDirection R i.succ*x 0)
    ring

theorem quadricTransverseCoordinates_injective (x y : Fin 20 → R)
    (h₁ : x 0=y 0) (h₂ : quadricTransverseCoordinates x=quadricTransverseCoordinates y) : x=y := by
  calc
    x = _ := quadricTransverseCoordinates_decomposition x
    _ = (fun i=>quadricDiscriminantDirection R i*y 0+Fin.cons (α:=fun _=>R) 0 (quadricTransverseCoordinates y) i) := by rw [h₁,h₂]
    _ = y := (quadricTransverseCoordinates_decomposition y).symm

def quadricSingularDiscriminant (x : Fin 20 → R) : Prop :=
  quadricDiscriminant x=0 ∧ ∀ i, quadricGradient i x=0

theorem quadricTransverseCoordinates_root (x : Fin 20 → R)
    (h : quadricSingularDiscriminant x) :
    let P := quadricDiscriminantLine (Fin.cons 0 (quadricTransverseCoordinates x))
    P.eval (x 0)=0 ∧ P.derivative.eval (x 0)=0 := by
  dsimp only
  rw [quadricDiscriminantLine_eval,quadricDiscriminantLine_derivative_eval,
    ← quadricTransverseCoordinates_decomposition x]
  simp [h.1,h.2]

theorem quadricTransverseCoordinates_resultant_zero {F : Type} [Field F]
    (x : Fin 20 → F) (h : quadricSingularDiscriminant x) :
    MvPolynomial.eval (quadricTransverseCoordinates x)
      (MvPolynomial.map (Int.castRingHom F) quadricResultantPolynomial)=0 := by
  rw [MvPolynomial.eval_map,quadricResultantPolynomial_eval]
  let P := quadricDiscriminantLine (Fin.cons 0 (quadricTransverseCoordinates x))
  have hp : P.natDegree≤24 := (quadricDiscriminantLine_top _).1
  have hq : P.derivative.natDegree≤23 := (Polynomial.natDegree_derivative_le P).trans
    (Nat.sub_le_sub_right hp 1)
  exact polynomialSylvester_commonRoot 24 23 P P.derivative hp hq (by decide) (x 0)
    (quadricTransverseCoordinates_root x h).1 (quadricTransverseCoordinates_root x h).2

end SelmerRank
