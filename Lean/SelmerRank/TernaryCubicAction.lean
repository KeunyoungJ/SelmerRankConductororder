import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] {n : ℕ}

def matrixLinearForms (g : Matrix (Fin n) (Fin n) F) (i : Fin n) : MvPolynomial (Fin n) F :=
  ∑ j, C (g i j)*X j

theorem matrixLinearForms_homogeneous (g : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    (matrixLinearForms g i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

def matrixSubstitution (g : Matrix (Fin n) (Fin n) F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  bind₁ (matrixLinearForms g)

theorem matrixSubstitution_homogeneous (g : Matrix (Fin n) (Fin n) F)
    {f : MvPolynomial (Fin n) F} {d : ℕ} (hf : f.IsHomogeneous d) :
    (matrixSubstitution g f).IsHomogeneous d := by
  unfold matrixSubstitution bind₁
  simpa only [one_mul] using hf.aeval (matrixLinearForms g) (matrixLinearForms_homogeneous g)

theorem matrixLinearForms_one (i : Fin n) :
    matrixLinearForms (1 : Matrix (Fin n) (Fin n) F) i = X i := by
  unfold matrixLinearForms
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem matrixSubstitution_one (f : MvPolynomial (Fin n) F) :
    matrixSubstitution 1 f = f := by
  unfold matrixSubstitution
  rw [show matrixLinearForms (1 : Matrix (Fin n) (Fin n) F) = X from funext matrixLinearForms_one,bind₁_X_left,AlgHom.id_apply]

theorem matrixSubstitution_mul (g h : Matrix (Fin n) (Fin n) F) (f : MvPolynomial (Fin n) F) :
    matrixSubstitution h (matrixSubstitution g f) = matrixSubstitution (g*h) f := by
  unfold matrixSubstitution
  rw [bind₁_bind₁]
  have he : (fun i => bind₁ (matrixLinearForms h) (matrixLinearForms g i)) = matrixLinearForms (g*h) := by
    funext i
    unfold matrixLinearForms
    simp only [map_sum,map_mul,bind₁_C_right,bind₁_X_right,Finset.mul_sum,Matrix.mul_apply,map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]

theorem matrixLinearForms_scalar (t : F) (i : Fin n) :
    matrixLinearForms (t • (1 : Matrix (Fin n) (Fin n) F)) i = C t * X i := by
  unfold matrixLinearForms
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem homogeneous_eval_scalar {f : MvPolynomial (Fin n) F} {d : ℕ} (hf : f.IsHomogeneous d)
    (t : F) :
    matrixSubstitution (t • (1 : Matrix (Fin n) (Fin n) F)) f = C (t^d)*f := by
  unfold matrixSubstitution
  rw [show matrixLinearForms (t • (1 : Matrix (Fin n) (Fin n) F)) = fun i => C t * X i from funext (matrixLinearForms_scalar t)]
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => rw [map_add,ihp,ihq,mul_add]
  | monomial a r hr =>
    rw [bind₁_monomial,monomial_eq]
    simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.prod]
    have ha : ∑ i ∈ a.support, a i = d := by
      change Finsupp.weight (fun _ : Fin n => (1:ℕ)) a = d at hr
      rw [← Finsupp.degree_eq_weight_one] at hr
      exact hr
    rw [ha,← C_pow]
    ring

abbrev TernaryCubic (F : Type) [Field F] := {f : MvPolynomial (Fin 3) F // f.IsHomogeneous 3}

def TernaryCubic.transform (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F) : TernaryCubic F :=
  ⟨C g.det⁻¹ * matrixSubstitution g f.val,(matrixSubstitution_homogeneous g f.property).C_mul _⟩

theorem TernaryCubic.transform_one (f : TernaryCubic F) : f.transform 1 = f := by
  apply Subtype.ext
  simp [transform,matrixSubstitution_one]

theorem TernaryCubic.transform_mul (f : TernaryCubic F) (g h : Matrix (Fin 3) (Fin 3) F) :
    (f.transform g).transform h = f.transform (g*h) := by
  apply Subtype.ext
  simp only [transform,map_mul,matrixSubstitution]
  rw [bind₁_C_right,← matrixSubstitution,← matrixSubstitution,matrixSubstitution_mul,
    Matrix.det_mul,_root_.mul_inv_rev,map_mul]
  unfold matrixSubstitution
  ring

theorem TernaryCubic.transform_scalar (f : TernaryCubic F) (t : F) (ht : t ≠ 0) :
    f.transform (t • (1 : Matrix (Fin 3) (Fin 3) F)) = f := by
  apply Subtype.ext
  simp only [transform,homogeneous_eval_scalar f.property,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ht),map_one,one_mul]

end SelmerRank
