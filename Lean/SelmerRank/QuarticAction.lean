import SelmerRank.QuarticLocalRepresentative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

/-- Substitution f(ax+by,cx+dy) without the determinant twist. -/
def BinaryQuartic.substitute (f : BinaryQuartic R) (a b c d : R) : BinaryQuartic R :=
  ⟨f.a₀*a^4+f.a₁*a^3*c+f.a₂*a^2*c^2+f.a₃*a*c^3+f.a₄*c^4,
   4*f.a₀*a^3*b+f.a₁*(a^3*d+3*a^2*b*c)+f.a₂*(2*a^2*c*d+2*a*b*c^2)+
     f.a₃*(3*a*c^2*d+b*c^3)+4*f.a₄*c^3*d,
   6*f.a₀*a^2*b^2+f.a₁*(3*a^2*b*d+3*a*b^2*c)+
     f.a₂*(a^2*d^2+4*a*b*c*d+b^2*c^2)+f.a₃*(3*a*c*d^2+3*b*c^2*d)+6*f.a₄*c^2*d^2,
   4*f.a₀*a*b^3+f.a₁*(3*a*b^2*d+b^3*c)+
     f.a₂*(2*a*b*d^2+2*b^2*c*d)+f.a₃*(a*d^3+3*b*c*d^2)+4*f.a₄*c*d^3,
   f.a₀*b^4+f.a₁*b^3*d+f.a₂*b^2*d^2+f.a₃*b*d^3+f.a₄*d^4⟩

theorem BinaryQuartic.substitute_eval (f : BinaryQuartic R) (a b c d x y : R) :
    (f.substitute a b c d).eval x y = f.eval (a*x+b*y) (c*x+d*y) := by
  unfold substitute eval
  ring

theorem BinaryQuartic.scaleCoeffs_eval (f : BinaryQuartic R) (t x y : R) :
    (f.scaleCoeffs t).eval x y = t*f.eval x y := by
  unfold scaleCoeffs eval
  ring

set_option maxHeartbeats 4000000 in
theorem BinaryQuartic.substitute_I (f : BinaryQuartic R) (a b c d : R) :
    (f.substitute a b c d).I = (a*d-b*c)^4*f.I := by
  unfold substitute I
  ring

set_option maxHeartbeats 8000000 in
theorem BinaryQuartic.substitute_J (f : BinaryQuartic R) (a b c d : R) :
    (f.substitute a b c d).J = (a*d-b*c)^6*f.J := by
  unfold substitute J
  ring

variable {F : Type} [Field F] [CharZero F]

theorem BinaryQuartic.eq_of_eval_eq (f g : BinaryQuartic F)
    (h : ∀ x y : F, f.eval x y = g.eval x y) : f = g := by
  have h0 := h 1 0
  have h1 := h 1 1
  have h2 := h (-1) 1
  have h3 := h 2 1
  have h4 := h 0 1
  simp only [eval] at h0 h1 h2 h3 h4
  have ha : f.a₀ = g.a₀ := by linear_combination h0
  have he : f.a₄ = g.a₄ := by linear_combination h4
  have hc : f.a₂ = g.a₂ := by linear_combination (h1+h2)/2-h0-h4
  have hb : f.a₁ = g.a₁ := by linear_combination h3/6-(h1-h2)/6-8*h0/3-2*hc/3-h4/6
  have hd : f.a₃ = g.a₃ := by linear_combination (h1-h2)/2-hb
  cases f
  cases g
  simp_all

/-- Right action in column-vector notation: (f|g)(x)=det(g)^(-2) f(gx). -/
def BinaryQuartic.transform (f : BinaryQuartic F) (g : Matrix (Fin 2) (Fin 2) F) : BinaryQuartic F :=
  (f.substitute (g 0 0) (g 0 1) (g 1 0) (g 1 1)).scaleCoeffs (g.det⁻¹^2)

omit [CharZero F] in
theorem BinaryQuartic.transform_eval (f : BinaryQuartic F) (g : Matrix (Fin 2) (Fin 2) F) (x y : F) :
    (f.transform g).eval x y =
      g.det⁻¹^2*f.eval (g 0 0*x+g 0 1*y) (g 1 0*x+g 1 1*y) := by
  rw [transform,scaleCoeffs_eval,substitute_eval]

theorem BinaryQuartic.transform_one (f : BinaryQuartic F) : f.transform 1 = f := by
  apply eq_of_eval_eq
  intro x y
  simp [transform_eval]

theorem BinaryQuartic.transform_mul (f : BinaryQuartic F) (g h : Matrix (Fin 2) (Fin 2) F) :
    (f.transform g).transform h = f.transform (g*h) := by
  apply eq_of_eval_eq
  intro x y
  rw [transform_eval,transform_eval,transform_eval,Matrix.det_mul,_root_.mul_inv_rev]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  have he₁ : g 0 0*(h 0 0*x+h 0 1*y)+g 0 1*(h 1 0*x+h 1 1*y) =
      (g 0 0*h 0 0+g 0 1*h 1 0)*x+(g 0 0*h 0 1+g 0 1*h 1 1)*y := by ring
  have he₂ : g 1 0*(h 0 0*x+h 0 1*y)+g 1 1*(h 1 0*x+h 1 1*y) =
      (g 1 0*h 0 0+g 1 1*h 1 0)*x+(g 1 0*h 0 1+g 1 1*h 1 1)*y := by ring
  rw [he₁,he₂]
  ring

omit [CharZero F] in
theorem BinaryQuartic.transform_I (f : BinaryQuartic F) (g : Matrix (Fin 2) (Fin 2) F)
    (hg : g.det ≠ 0) : (f.transform g).I = f.I := by
  rw [transform,quartic_I_scale,substitute_I,← Matrix.det_fin_two]
  field_simp

omit [CharZero F] in
theorem BinaryQuartic.transform_J (f : BinaryQuartic F) (g : Matrix (Fin 2) (Fin 2) F)
    (hg : g.det ≠ 0) : (f.transform g).J = f.J := by
  rw [transform,quartic_J_scale,substitute_J,← Matrix.det_fin_two]
  field_simp

theorem BinaryQuartic.transform_scalar (f : BinaryQuartic F) (t : F) (ht : t ≠ 0) :
    f.transform (t • (1 : Matrix (Fin 2) (Fin 2) F)) = f := by
  apply eq_of_eval_eq
  intro x y
  rw [transform_eval,Matrix.det_smul,Matrix.det_one,Fintype.card_fin]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,ite_true,show (0:Fin 2) ≠ 1 by decide,
    show (1:Fin 2) ≠ 0 by decide,ite_false,mul_one,mul_zero,zero_mul,add_zero,zero_add]
  unfold eval
  field_simp

end SelmerRank
