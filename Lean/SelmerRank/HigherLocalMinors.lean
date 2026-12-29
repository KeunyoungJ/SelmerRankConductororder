import SelmerRank.QuadricDiscriminantCoordinates
import SelmerRank.QuadricForbiddenPatterns
import SelmerRank.PfaffianDiscriminant

/-! Discriminant certificates for the Jacobian minors at the first
coordinate vector. All identities hold over arbitrary commutative rings. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R]

theorem quadric_minor_certificate (I : Ideal R) (Q P : Matrix (Fin 4) (Fin 4) R)
    (hr : ∀ j, Q 0 j ∈ I) (hc : ∀ i, Q i 0 ∈ I) (hp : P 0 0 ∈ I) :
    (quadricResolventQuartic Q P).discInvariant ∈ I := by
  rw [←Ideal.Quotient.eq_zero_iff_mem,←BinaryQuartic.map_discInvariant,quadricResolventQuartic_map]
  obtain ⟨h₀,h₁⟩ := resolvent_double_root (Q.map (Ideal.Quotient.mk I)) (P.map (Ideal.Quotient.mk I))
    (fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (hr j))
    (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hc i))
    (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  simp only [BinaryQuartic.discInvariant,BinaryQuartic.I,BinaryQuartic.J,h₀,h₁]
  ring

def pivotMatrix (a : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0,a,0,0,0;-a,0,0,0,0;0,0,0,0,0;0,0,0,0,0;0,0,0,0,0]

def pivotRow (x : Fin 50 → R) (i : Fin 5) : Fin 3 → R :=
  ![pfaffianCoordinateMatrices x i 2 3,pfaffianCoordinateMatrices x i 2 4,
    pfaffianCoordinateMatrices x i 3 4]

theorem pivot_derivative (x : Fin 50 → R) (a : R) (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (i k : Fin 5) :
    pfaffianDerivativeCoefficient x i k 0 =
      ![0,0,a*pivotRow x k 2,-a*pivotRow x k 1,a*pivotRow x k 0] i := by
  fin_cases i <;> simp [pfaffianDerivativeCoefficient,pfaffianOrderedCoefficient,
    hM,pivotMatrix,pivotRow,Fin.succAbove] <;> ring

theorem pivot_omega (x : Fin 50 → R) (a : R) (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (l : Fin 10) :
    let b := pfaffianOmegaComplement l
    pfaffianOmegaOrderedCoefficient x l 0 0 =
      -(b.2.2.2:R) * a^2 * (Matrix.of ![pivotRow x b.1,pivotRow x b.2.1,pivotRow x b.2.2.1]).det := by
  dsimp only [pfaffianOmegaOrderedCoefficient]
  simp only [pivot_derivative x a hM,Fin.sum_univ_succ,Matrix.det_fin_three]
  simp [pivotRow,pfaffianCoordinateMatrices]
  ring

theorem pivot_certificate (I : Ideal R) (x : Fin 50 → R) (a : R)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (h : ∀ i j k, a^2 * (Matrix.of ![pivotRow x i,pivotRow x j,pivotRow x k]).det ∈ I) :
    pfaffianDiscriminant x ∈ I := by
  rw [pfaffianDiscriminant,Matrix.det_succ_column _ (0:Fin 15)]
  apply I.sum_mem
  intro i _
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_left
  rw [pfaffianDiscriminantMatrix]
  split
  · rename_i hi
    let b : Fin 5 := ⟨i.val,hi⟩
    change orderedQuadraticCoeff (pfaffianOrderedCoefficient x b) 0 ∈ I
    clear_value b
    fin_cases b <;> simp [orderedQuadraticCoeff,pfaffianQuadraticMonomial,pfaffianOrderedCoefficient,
      hM,pivotMatrix,Fin.succAbove]
  · rename_i hi
    let b : Fin 10 := ⟨i.val-5,by omega⟩
    change orderedQuadraticCoeff (pfaffianOmegaOrderedCoefficient x b) 0 ∈ I
    simp [orderedQuadraticCoeff,pfaffianQuadraticMonomial,pivot_omega x a hM,mul_assoc]
    exact Ideal.mul_mem_left _ _ (h _ _ _)

end SelmerRank.HigherRecord
