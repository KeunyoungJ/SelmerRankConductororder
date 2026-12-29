import SelmerRank.PfaffianForbiddenData
import SelmerRank.HomogeneousDiscriminant

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

def pfaffianCoordinateEntry (x : Fin 50→R) (a : Fin 5) (k : Fin 10) : R :=
  x ⟨10*a.val+k.val,by omega⟩

/-- The 50 independent entries, in the established Pfaffian weight
table order, reconstructed as five alternating matrices. -/
def pfaffianCoordinateMatrices (x : Fin 50→R) (a : Fin 5) : Matrix (Fin 5) (Fin 5) R :=
  let z := pfaffianCoordinateEntry x a
  !![0,z 0,z 1,z 2,z 3;
     -z 0,0,z 4,z 5,z 6;
     -z 1,-z 4,0,z 7,z 8;
     -z 2,-z 5,-z 7,0,z 9;
     -z 3,-z 6,-z 8,-z 9,0]

theorem pfaffianCoordinateMatrices_skew (x : Fin 50→R) (a : Fin 5) :
    (pfaffianCoordinateMatrices x a).transpose= -pfaffianCoordinateMatrices x a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pfaffianCoordinateMatrices]

def pfaffianCoordinateModel {F : Type} [Field F] (x : Fin 50→F) : AlternatingFive F :=
  ⟨pfaffianCoordinateMatrices x,pfaffianCoordinateMatrices_skew x⟩

theorem pfaffianCoordinateModel_coeff {F : Type} [Field F] (x : Fin 50→F) (k : Fin 50) :
    pfaffianModelCoeff (pfaffianCoordinateModel x) k.val=x k := by
  fin_cases k <;> rfl

/-- Ordered coefficient of the signed Pfaffian obtained by omitting row i.
For r≠s the coefficient of x_r x_s is the sum of the two ordered
coefficients. The sign is the standard alternating Pfaffian vector sign. -/
def pfaffianOrderedCoefficient (x : Fin 50→R) (i r s : Fin 5) : R :=
  let M := pfaffianCoordinateMatrices x r
  let N := pfaffianCoordinateMatrices x s
  let a := i.succAbove 0
  let b := i.succAbove 1
  let c := i.succAbove 2
  let d := i.succAbove 3
  (-1)^i.val*(M a b*N c d-M a c*N b d+M a d*N b c)

def pfaffianDerivativeCoefficient (x : Fin 50→R) (i k r : Fin 5) : R :=
  pfaffianOrderedCoefficient x i k r+pfaffianOrderedCoefficient x i r k

/-- The increasing complementary three indices for each pair of marked
indices, with the sign of the resulting five-element permutation. -/
def pfaffianOmegaComplement : Fin 10→Fin 5 × Fin 5 × Fin 5 × ℤ :=
  ![(2,3,4,1),(1,3,4,-1),(1,2,4,1),(1,2,3,-1),(0,3,4,1),(0,2,4,-1),(0,2,3,1),(0,1,4,1),(0,1,3,-1),(0,1,2,1)]

def pfaffianOmegaOrderedCoefficient (x : Fin 50→R) (a : Fin 10) (r s : Fin 5) : R :=
  let b := pfaffianOmegaComplement a
  (b.2.2.2:R)*∑ i : Fin 5,∑ j : Fin 5,
    pfaffianDerivativeCoefficient x i b.1 r*
      pfaffianCoordinateMatrices x b.2.1 i j*
      pfaffianDerivativeCoefficient x j b.2.2.1 s

def pfaffianQuadraticMonomial : Fin 15→Fin 5 × Fin 5 :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]

def orderedQuadraticCoeff (B : Fin 5→Fin 5→R) (k : Fin 15) : R :=
  let p := pfaffianQuadraticMonomial k
  B p.1 p.2 + if p.1=p.2 then 0 else B p.2 p.1

def pfaffianDiscriminantMatrix (x : Fin 50→R) : Matrix (Fin 15) (Fin 15) R :=
  fun i j=>if h : i.val<5 then orderedQuadraticCoeff (pfaffianOrderedCoefficient x ⟨i.val,h⟩) j
    else orderedQuadraticCoeff (pfaffianOmegaOrderedCoefficient x ⟨i.val-5,by omega⟩) j

/-- The determinant formula of Fisher, The invariants of a genus one
curve, §8, following Algorithm 8.5. The first five rows contain the
signed Pfaffians; the last ten contain the differential quadrics Ω. -/
def pfaffianDiscriminant (x : Fin 50→R) : R := (pfaffianDiscriminantMatrix x).det

def pfaffianDiscriminantPolynomial : MvPolynomial (Fin 50) ℤ :=
  pfaffianDiscriminant MvPolynomial.X

theorem pfaffianCoordinateMatrices_map (x : Fin 50→R) (φ : R→+*S) (a : Fin 5) :
    pfaffianCoordinateMatrices (fun i=>φ (x i)) a=(pfaffianCoordinateMatrices x a).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pfaffianCoordinateMatrices,pfaffianCoordinateEntry,Matrix.map_apply]

theorem pfaffianOrderedCoefficient_map (x : Fin 50→R) (φ : R→+*S) (i r s : Fin 5) :
    pfaffianOrderedCoefficient (fun k=>φ (x k)) i r s=φ (pfaffianOrderedCoefficient x i r s) := by
  simp [pfaffianOrderedCoefficient,pfaffianCoordinateMatrices_map,Matrix.map_apply,map_mul,map_pow,map_add,map_sub]

theorem pfaffianDerivativeCoefficient_map (x : Fin 50→R) (φ : R→+*S) (i k r : Fin 5) :
    pfaffianDerivativeCoefficient (fun j=>φ (x j)) i k r=φ (pfaffianDerivativeCoefficient x i k r) := by
  simp [pfaffianDerivativeCoefficient,pfaffianOrderedCoefficient_map,map_add]

theorem pfaffianOmegaOrderedCoefficient_map (x : Fin 50→R) (φ : R→+*S) (a : Fin 10) (r s : Fin 5) :
    pfaffianOmegaOrderedCoefficient (fun k=>φ (x k)) a r s=φ (pfaffianOmegaOrderedCoefficient x a r s) := by
  simp [pfaffianOmegaOrderedCoefficient,pfaffianDerivativeCoefficient_map,pfaffianCoordinateMatrices_map,
    Matrix.map_apply,map_sum,map_mul,map_intCast]

theorem pfaffianDiscriminantMatrix_map (x : Fin 50→R) (φ : R→+*S) :
    pfaffianDiscriminantMatrix (fun k=>φ (x k))=(pfaffianDiscriminantMatrix x).map φ := by
  ext i j
  simp only [pfaffianDiscriminantMatrix,Matrix.map_apply]
  split
  · by_cases h : (pfaffianQuadraticMonomial j).1=(pfaffianQuadraticMonomial j).2 <;>
      simp [orderedQuadraticCoeff,pfaffianOrderedCoefficient_map,map_add,h]
  · by_cases h : (pfaffianQuadraticMonomial j).1=(pfaffianQuadraticMonomial j).2 <;>
      simp [orderedQuadraticCoeff,pfaffianOmegaOrderedCoefficient_map,map_add,h]

theorem pfaffianDiscriminant_map (x : Fin 50→R) (φ : R→+*S) :
    φ (pfaffianDiscriminant x)=pfaffianDiscriminant (fun i=>φ (x i)) := by
  unfold pfaffianDiscriminant
  rw [φ.map_det]
  change ((pfaffianDiscriminantMatrix x).map φ).det=_
  rw [pfaffianDiscriminantMatrix_map]

theorem pfaffianDiscriminantPolynomial_eval (x : Fin 50→R) :
    MvPolynomial.eval x (pfaffianDiscriminantPolynomial.map (Int.castRingHom R))=pfaffianDiscriminant x := by
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂Hom (Int.castRingHom R) x _=_
  rw [pfaffianDiscriminantPolynomial,pfaffianDiscriminant_map]
  congr 1
  funext i
  exact MvPolynomial.eval₂Hom_X' _ _ _

end SelmerRank
