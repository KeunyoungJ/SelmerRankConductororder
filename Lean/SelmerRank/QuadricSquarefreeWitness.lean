import SelmerRank.QuadricDiscriminantCoordinates
import SelmerRank.PolynomialSylvesterNonzero
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Matrix Polynomial
open scoped Classical BigOperators

namespace SelmerRank

/-- A concrete line whose discriminant has only simple roots in characteristic
101. The first coordinate is zero so it lies in the transverse slice. -/
def quadricSquarefreeBase (R : Type) [CommRing R] : Fin 20 → R :=
  ![0,0,0,0,1,0,0,2,0,3,0,1,0,0,0,1,0,1,1,2]

theorem binaryQuartic_eq_of_eval_eq_domain {R : Type} [CommRing R] [IsDomain R]
    (h₂ : (2:R)≠0) (h₃ : (3:R)≠0) (f g : BinaryQuartic R)
    (h : ∀ x y : R, f.eval x y=g.eval x y) : f=g := by
  have h0 := h 1 0
  have h1 := h 1 1
  have h2 := h (-1) 1
  have h3 := h 2 1
  have h4 := h 0 1
  simp only [BinaryQuartic.eval] at h0 h1 h2 h3 h4
  have ha : f.a₀=g.a₀ := by linear_combination h0
  have he : f.a₄=g.a₄ := by linear_combination h4
  have hc : f.a₂=g.a₂ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2:R)*(f.a₂-g.a₂)=0 by
      linear_combination h1+h2-2*ha-2*he)).resolve_left h₂
  have hb : f.a₁=g.a₁ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2*3:R)*(f.a₁-g.a₁)=0 by
      linear_combination h3-(h1-h2)-16*ha-4*hc-he)).resolve_left (mul_ne_zero h₂ h₃)
  have hd : f.a₃=g.a₃ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2:R)*(f.a₃-g.a₃)=0 by
      linear_combination h1-h2-2*hb)).resolve_left h₂
  exact BinaryQuartic.eq_of_coeff_eq ha hb hc hd he

def quadricSquarefreeResolvent (R : Type) [CommRing R] : BinaryQuartic R[X] :=
  ⟨16*X^4+96*X^3+176*X^2+96*X,
   96*X^4+400*X^3+448*X^2+112*X,
   176*X^4+448*X^3+208*X^2-112*X-96,
   96*X^4+112*X^3-112*X^2-272*X-112,
   -96*X^2-112*X-16⟩

theorem quadricSquarefreeBase_resolvent :
    let z := fun i=>C (quadricDiscriminantDirection ℤ i)*X+C (quadricSquarefreeBase ℤ i)
    quadricResolventQuartic (quadricCoordinates z).1 (quadricCoordinates z).2 =
      quadricSquarefreeResolvent ℤ := by
  dsimp only
  apply binaryQuartic_eq_of_eval_eq_domain (by norm_num) (by norm_num)
  intro x y
  rw [quadricResolventQuartic_eval,quadricResolvent]
  let z := fun i=>C (quadricDiscriminantDirection ℤ i)*X+C (quadricSquarefreeBase ℤ i)
  have h : x • (quadricCoordinates z).1+y • (quadricCoordinates z).2 =
      !![x*X,y,0,0;
         y,x*(X+1)+y*X,y,0;
         0,y,x*(X+2)+y*(2*X+1),y;
         0,0,y,x*(X+3)+y*(3*X+2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z,quadricCoordinates,quadricSquarefreeBase,
      quadricDiscriminantDirection,Matrix.add_apply,smul_eq_mul]
  rw [h]
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,
    quadricSquarefreeResolvent,BinaryQuartic.eval,show (1:Fin 4).succAbove (2:Fin 3)=3 by decide]
  ring

theorem quadricSquarefreeBase_discriminant :
    quadricDiscriminantLine (quadricSquarefreeBase ℤ)=(quadricSquarefreeResolvent ℤ).discInvariant := by
  exact congrArg BinaryQuartic.discInvariant quadricSquarefreeBase_resolvent

end SelmerRank
