import SelmerRank.PfaffianDiscriminant
import SelmerRank.TernaryCubicDiscriminantDegree

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
local notation "V" => MvPolynomial (Fin 50) ℤ
local notation "x" => (MvPolynomial.X : Fin 50→V)

theorem pfaffianCoordinateEntry_homogeneous (a : Fin 5) (k : Fin 10) :
    (pfaffianCoordinateEntry x a k).IsHomogeneous 1 :=
  isHomogeneous_X _ _

theorem pfaffianCoordinateMatrices_homogeneous (a i j : Fin 5) :
    (pfaffianCoordinateMatrices x a i j).IsHomogeneous 1 := by
  fin_cases i <;> fin_cases j <;> simp only [pfaffianCoordinateMatrices,Matrix.of_apply,
    Matrix.cons_val_zero',Matrix.cons_val_succ'] <;>
    first | exact isHomogeneous_zero (Fin 50) ℤ 1 | exact pfaffianCoordinateEntry_homogeneous _ _ |
      exact (pfaffianCoordinateEntry_homogeneous _ _).neg

theorem pfaffianOrderedCoefficient_homogeneous (i r s : Fin 5) :
    (pfaffianOrderedCoefficient x i r s).IsHomogeneous 2 := by
  unfold pfaffianOrderedCoefficient
  let a := i.succAbove (0:Fin 4)
  let b := i.succAbove (1:Fin 4)
  let c := i.succAbove (2:Fin 4)
  let d := i.succAbove (3:Fin 4)
  have h₁ := (pfaffianCoordinateMatrices_homogeneous r a b).mul (pfaffianCoordinateMatrices_homogeneous s c d)
  have h₂ := (pfaffianCoordinateMatrices_homogeneous r a c).mul (pfaffianCoordinateMatrices_homogeneous s b d)
  have h₃ := (pfaffianCoordinateMatrices_homogeneous r a d).mul (pfaffianCoordinateMatrices_homogeneous s b c)
  have hs : ((-1:V)^i.val).IsHomogeneous 0 := by
    have hh : (-1:V).IsHomogeneous 0 := (isHomogeneous_one (Fin 50) ℤ).neg
    simpa only [zero_mul] using hh.pow i.val
  exact hs.mul ((h₁.sub h₂).add h₃)

theorem pfaffianDerivativeCoefficient_homogeneous (i k r : Fin 5) :
    (pfaffianDerivativeCoefficient x i k r).IsHomogeneous 2 :=
  (pfaffianOrderedCoefficient_homogeneous i k r).add (pfaffianOrderedCoefficient_homogeneous i r k)

theorem pfaffianOmegaOrderedCoefficient_homogeneous (a : Fin 10) (r s : Fin 5) :
    (pfaffianOmegaOrderedCoefficient x a r s).IsHomogeneous 5 := by
  unfold pfaffianOmegaOrderedCoefficient
  let b := pfaffianOmegaComplement a
  change ((b.2.2.2:V)*∑ i : Fin 5,∑ j : Fin 5,
    pfaffianDerivativeCoefficient x i b.1 r*pfaffianCoordinateMatrices x b.2.1 i j*
      pfaffianDerivativeCoefficient x j b.2.2.1 s).IsHomogeneous 5
  rw [← map_intCast (MvPolynomial.C : ℤ→+*V)]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact ((pfaffianDerivativeCoefficient_homogeneous i b.1 r).mul
    (pfaffianCoordinateMatrices_homogeneous b.2.1 i j)).mul
      (pfaffianDerivativeCoefficient_homogeneous j b.2.2.1 s)

theorem orderedQuadraticCoeff_homogeneous (B : Fin 5→Fin 5→V) (d : ℕ)
    (h : ∀ i j,(B i j).IsHomogeneous d) (k : Fin 15) :
    (orderedQuadraticCoeff B k).IsHomogeneous d := by
  unfold orderedQuadraticCoeff
  apply (h _ _).add
  split
  · exact isHomogeneous_zero (Fin 50) ℤ d
  · exact h _ _

theorem pfaffianDiscriminantPolynomial_homogeneous :
    pfaffianDiscriminantPolynomial.IsHomogeneous 60 := by
  let d : Fin 15→ℕ := fun i=>if i.val<5 then 2 else 5
  have hd : ∑ i,d i=60 := by decide
  rw [← hd]
  unfold pfaffianDiscriminantPolynomial pfaffianDiscriminant
  apply mvPolynomial_det_homogeneous_rows
  intro i j
  by_cases hi : i.val<5
  · simp only [pfaffianDiscriminantMatrix, dite_eq_left hi,d,ite_eq_left hi]
    exact orderedQuadraticCoeff_homogeneous _ 2 (fun r s=>pfaffianOrderedCoefficient_homogeneous _ r s) j
  · simp only [pfaffianDiscriminantMatrix,dite_eq_right hi,d,ite_eq_right hi]
    exact orderedQuadraticCoeff_homogeneous _ 5 (fun r s=>pfaffianOmegaOrderedCoefficient_homogeneous _ r s) j

end SelmerRank
