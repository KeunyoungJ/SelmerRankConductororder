import SelmerRank.PfaffianDiscriminantDegree
import SelmerRank.PfaffianBaseChange

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def orderedQuadraticPolynomial (B : Fin 5→Fin 5→R) : MvPolynomial (Fin 5) R :=
  ∑ r,∑ s,C (B r s)*X r*X s

theorem orderedQuadraticPolynomial_derivative (B : Fin 5→Fin 5→R) (k : Fin 5) :
    pderiv k (orderedQuadraticPolynomial B)=∑ r,C (B k r+B r k)*X r := by
  unfold orderedQuadraticPolynomial
  simp only [map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_X,Pi.single_apply,
    C_add,add_mul,Finset.sum_add_distrib]
  -- Sum the two terms over the marked derivative coordinate.
  have h1 : (∑ r : Fin 5,∑ s : Fin 5,C (B r s)*(if r=k then 1 else 0)*X s)=
      ∑ s : Fin 5,C (B k s)*X s := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  have h2 : (∑ r : Fin 5,∑ s : Fin 5,C (B r s)*X r*(if s=k then 1 else 0))=
      ∑ r : Fin 5,C (B r k)*X r := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single k]
    · simp
    · intro s _ hs; simp [hs]
    · simp
  rw [h1,h2]

def pfaffianMatrixLinearPolynomial (x : Fin 50→R) (i j : Fin 5) : MvPolynomial (Fin 5) R :=
  ∑ a,C (pfaffianCoordinateMatrices x a i j)*X a

def pfaffianSignedPolynomial (x : Fin 50→R) (i : Fin 5) : MvPolynomial (Fin 5) R :=
  let a := i.succAbove 0
  let b := i.succAbove 1
  let c := i.succAbove 2
  let d := i.succAbove 3
  let L := pfaffianMatrixLinearPolynomial x
  C ((-1:R)^i.val)*(L a b*L c d-L a c*L b d+L a d*L b c)

theorem pfaffianSignedPolynomial_eq (x : Fin 50→R) (i : Fin 5) :
    pfaffianSignedPolynomial x i=orderedQuadraticPolynomial (pfaffianOrderedCoefficient x i) := by
  unfold pfaffianSignedPolynomial pfaffianMatrixLinearPolynomial orderedQuadraticPolynomial pfaffianOrderedCoefficient
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    map_mul,map_pow,map_add,map_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem pfaffianSignedPolynomial_derivative (x : Fin 50→R) (i k : Fin 5) :
    pderiv k (pfaffianSignedPolynomial x i)=
      ∑ r,C (pfaffianDerivativeCoefficient x i k r)*X r := by
  rw [pfaffianSignedPolynomial_eq,orderedQuadraticPolynomial_derivative]
  rfl

theorem pfaffianMatrixLinearPolynomial_derivative (x : Fin 50→R) (i j k : Fin 5) :
    pderiv k (pfaffianMatrixLinearPolynomial x i j)=C (pfaffianCoordinateMatrices x k i j) := by
  unfold pfaffianMatrixLinearPolynomial
  simp only [map_sum,pderiv_C_mul,pderiv_X]
  rw [Finset.sum_eq_single k]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

/-- Fisher's differential quadratic for the ordered complement. -/
def pfaffianOmegaPolynomial (x : Fin 50→R) (a : Fin 10) : MvPolynomial (Fin 5) R :=
  let b := pfaffianOmegaComplement a
  C (b.2.2.2:R)*∑ i : Fin 5,∑ j : Fin 5,
    pderiv b.1 (pfaffianSignedPolynomial x i)*
      pderiv b.2.1 (pfaffianMatrixLinearPolynomial x i j)*
      pderiv b.2.2.1 (pfaffianSignedPolynomial x j)

theorem sum_four_reorder {ι T : Type} [Fintype ι] [AddCommMonoid T] (f : ι→ι→ι→ι→T) :
    (∑ i,∑ j,∑ s,∑ r,f i j s r)=(∑ r,∑ s,∑ i,∑ j,f i j s r) := by
  calc
    _ = ∑ i,∑ j,∑ r,∑ s,f i j s r := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
    _ = ∑ i,∑ r,∑ j,∑ s,f i j s r := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    _ = ∑ r,∑ i,∑ j,∑ s,f i j s r := by rw [Finset.sum_comm]
    _ = ∑ r,∑ i,∑ s,∑ j,f i j s r := by
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_comm]

theorem pfaffianOmegaPolynomial_eq (x : Fin 50→R) (a : Fin 10) :
    pfaffianOmegaPolynomial x a=orderedQuadraticPolynomial (pfaffianOmegaOrderedCoefficient x a) := by
  unfold pfaffianOmegaPolynomial orderedQuadraticPolynomial pfaffianOmegaOrderedCoefficient
  simp only [pfaffianSignedPolynomial_derivative,pfaffianMatrixLinearPolynomial_derivative,
    Finset.mul_sum,Finset.sum_mul,map_mul,map_sum]
  rw [sum_four_reorder]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

end SelmerRank
