import SelmerRank.QuadricDiscriminantDegreeTop
import SelmerRank.QuarticLocalSmooth

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Polynomial
open scoped Classical BigOperators

namespace SelmerRank

variable {R S : Type} [CommRing R] [CommRing S]

theorem BinaryQuartic.map_sum {ι : Type} (B : Finset ι) (f : ι → BinaryQuartic R) (φ : R →+* S) :
    (BinaryQuartic.sum B f).map φ=BinaryQuartic.sum B (fun i=>(f i).map φ) := by
  simp [BinaryQuartic.map,BinaryQuartic.sum]

theorem fourLinearQuartic_map (a b : Fin 4 → R) (φ : R →+* S) :
    (fourLinearQuartic a b).map φ=fourLinearQuartic (fun i=>φ (a i)) (fun i=>φ (b i)) := by
  simp [fourLinearQuartic,BinaryQuartic.map,map_add,map_mul]

theorem quadricResolventQuartic_map (Q P : Matrix (Fin 4) (Fin 4) R) (φ : R →+* S) :
    (quadricResolventQuartic Q P).map φ=quadricResolventQuartic (Q.map φ) (P.map φ) := by
  unfold quadricResolventQuartic
  rw [BinaryQuartic.map_scaleCoeffs,BinaryQuartic.map_sum,map_ofNat]
  congr 1
  apply congrArg (BinaryQuartic.sum Finset.univ)
  funext σ
  rw [BinaryQuartic.map_scaleCoeffs,fourLinearQuartic_map,map_intCast]
  rfl

/-- All twenty independent coefficients of two symmetric Gram matrices,
in the same upper triangular order as the level-four weight table. -/
def quadricCoordinates (x : Fin 20 → R) : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (!![x 0,x 1,x 2,x 3;
     x 1,x 4,x 5,x 6;
     x 2,x 5,x 7,x 8;
     x 3,x 6,x 8,x 9],
   !![x 10,x 11,x 12,x 13;
     x 11,x 14,x 15,x 16;
     x 12,x 15,x 17,x 18;
     x 13,x 16,x 18,x 19])

def quadricDiscriminant (x : Fin 20 → R) : R :=
  (quadricResolventQuartic (quadricCoordinates x).1 (quadricCoordinates x).2).discInvariant

theorem quadricCoordinates_map (x : Fin 20 → R) (φ : R →+* S) :
    quadricCoordinates (fun i=>φ (x i))=
      ((quadricCoordinates x).1.map φ,(quadricCoordinates x).2.map φ) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem quadricDiscriminant_map (x : Fin 20 → R) (φ : R →+* S) :
    φ (quadricDiscriminant x)=quadricDiscriminant (fun i=>φ (x i)) := by
  unfold quadricDiscriminant
  rw [← BinaryQuartic.map_discInvariant,quadricResolventQuartic_map,quadricCoordinates_map]

/-- The fixed direction Q=I, P=diag(0,1,2,3) has four distinct
resolvent roots away from two and three. -/
def quadricDiscriminantDirection (R : Type) [CommRing R] : Fin 20 → R :=
  ![1,0,0,0,1,0,0,1,0,1,0,0,0,0,1,0,0,2,0,3]

theorem quadricDirection_matrices :
    quadricCoordinates (quadricDiscriminantDirection R)=
      ((1:Matrix (Fin 4) (Fin 4) R),Matrix.diagonal ![0,1,2,3]) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [quadricCoordinates,quadricDiscriminantDirection]

theorem quadricDirection_resolvent {F : Type} [Field F] [CharZero F] :
    quadricResolventQuartic (quadricCoordinates (quadricDiscriminantDirection F)).1
      (quadricCoordinates (quadricDiscriminantDirection F)).2=
        ⟨16,96,176,96,0⟩ := by
  rw [quadricDirection_matrices]
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [quadricResolventQuartic_eval,quadricResolvent]
  have h : x • (1 : Matrix (Fin 4) (Fin 4) F)+y • Matrix.diagonal ![0,1,2,3] =
      Matrix.diagonal (fun i=>x+y*(![0,1,2,3]:Fin 4→F) i) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply,Matrix.diagonal_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
  rw [h,Matrix.det_diagonal]
  simp [BinaryQuartic.eval,Fin.prod_univ_succ]
  ring

theorem quadricDirection_discriminant {F : Type} [Field F] [CharZero F] :
    quadricDiscriminant (quadricDiscriminantDirection F)=65229815808 := by
  rw [quadricDiscriminant,quadricDirection_resolvent]
  norm_num [BinaryQuartic.discInvariant,BinaryQuartic.I,BinaryQuartic.J]

def quadricDiscriminantLine (x : Fin 20 → R) : R[X] :=
  quadricDiscriminant (fun i=>C (quadricDiscriminantDirection R i)*X+C (x i))

theorem quadricDiscriminantLine_eval (x : Fin 20 → R) (t : R) :
    (quadricDiscriminantLine x).eval t=
      quadricDiscriminant (fun i=>quadricDiscriminantDirection R i*t+x i) := by
  change evalRingHom t (quadricDiscriminantLine x)=_
  rw [quadricDiscriminantLine,quadricDiscriminant_map]
  congr 1
  funext i
  simp

theorem quadricDiscriminantLine_top (x : Fin 20 → R) :
    PolynomialDegreeTop 24 (quadricDiscriminantLine x)
      (quadricDiscriminant (quadricDiscriminantDirection R)) := by
  let y := fun i : Fin 20=>C (quadricDiscriminantDirection R i)*X+C (x i)
  have hy (i : Fin 20) : PolynomialDegreeTop 1 (y i) (quadricDiscriminantDirection R i) :=
    PolynomialDegreeTop.linear _ _
  apply quadricDiscriminant_degreeTop
  · intro i j
    change PolynomialDegreeTop 1 ((quadricCoordinates y).1 i j) _
    fin_cases i <;> fin_cases j <;> exact hy _
  · intro i j
    change PolynomialDegreeTop 1 ((quadricCoordinates y).2 i j) _
    fin_cases i <;> fin_cases j <;> exact hy _

theorem quadricDiscriminantLine_degree_leading {F : Type} [Field F] [CharZero F]
    (x : Fin 20 → F) : (quadricDiscriminantLine x).natDegree=24 ∧
      (quadricDiscriminantLine x).leadingCoeff=65229815808 := by
  have h := quadricDiscriminantLine_top x
  rw [quadricDirection_discriminant] at h
  exact h.degree_leading (by norm_num)

end SelmerRank
