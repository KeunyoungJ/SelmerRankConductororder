import SelmerRank.QuarticGradientRank
import Mathlib.Algebra.Polynomial.Taylor

set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def BinaryQuartic.ofCoeffs (x : Fin 5 → R) : BinaryQuartic R :=
  ⟨x 0,x 1,x 2,x 3,x 4⟩

omit [CommRing R] in
theorem BinaryQuartic.coeffs_ofCoeffs (x : Fin 5 → R) :
    (BinaryQuartic.ofCoeffs x).coeffs=x := by
  funext i
  fin_cases i <;> rfl

omit [CommRing R] in
theorem BinaryQuartic.ofCoeffs_coeffs (f : BinaryQuartic R) :
    BinaryQuartic.ofCoeffs f.coeffs=f := by cases f; rfl

def BinaryQuartic.addDirection (f : BinaryQuartic R) (t : R) (h : Fin 5 → R) : BinaryQuartic R :=
  BinaryQuartic.ofCoeffs (fun i => f.coeffs i+t*h i)

theorem BinaryQuartic.I_addDirection (f : BinaryQuartic R) (t : R) (h : Fin 5 → R) :
    (f.addDirection t h).I =
      f.I+t*dotProduct f.gradientI h+t^2*(BinaryQuartic.ofCoeffs h).I := by
  simp [addDirection,ofCoeffs,coeffs,I,gradientI,dotProduct,Fin.sum_univ_succ]
  ring

theorem BinaryQuartic.J_addDirection_squareZero (f : BinaryQuartic R) (t : R)
    (h : Fin 5 → R) (ht : t^2=0) :
    (f.addDirection t h).J = f.J+t*dotProduct f.gradientJ h := by
  have h3 : t^3=0 := by rw [pow_succ,ht,zero_mul]
  simp [addDirection,ofCoeffs,coeffs,J,gradientJ,dotProduct,Fin.sum_univ_succ]
  ring_nf
  simp [ht,h3]

theorem BinaryQuartic.I_addDirection_squareZero (f : BinaryQuartic R) (t : R)
    (h : Fin 5 → R) (ht : t^2=0) :
    (f.addDirection t h).I = f.I+t*dotProduct f.gradientI h := by
  rw [I_addDirection,ht,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
/-- First-order action of a projective linear change, computed over any
ring with a square-zero parameter. -/
theorem BinaryQuartic.transform_squareZero (f : BinaryQuartic R) (t a b c : R) (ht : t^2=0) :
    (f.substitute (1+t*a) (t*b) (t*c) 1).scaleCoeffs ((1-t*a)^2) =
      f.addDirection t (fun i => a*f.tangentDiagonal i+b*f.tangentUpper i+c*f.tangentLower i) := by
  have hp (n : ℕ) (hn : 2 ≤ n) : t^n=0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk,pow_add,ht,zero_mul]
  simp [substitute,scaleCoeffs,addDirection,ofCoeffs,coeffs,tangentDiagonal,tangentUpper,tangentLower]
  repeat' constructor <;> ring_nf <;> simp [ht,hp]

end SelmerRank
