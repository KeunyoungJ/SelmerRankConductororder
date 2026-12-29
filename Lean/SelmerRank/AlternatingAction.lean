import SelmerRank.RepresentationArithmetic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F]

abbrev AlternatingFive (F : Type) [Field F] :=
  {A : Fin 5 → Matrix (Fin 5) (Fin 5) F // ∀ i, (A i).transpose = -A i}

def alternatingLinearCombination (A : Fin 5 → Matrix (Fin 5) (Fin 5) F)
    (h : Matrix (Fin 5) (Fin 5) F) (i : Fin 5) : Matrix (Fin 5) (Fin 5) F :=
  ∑ j, h i j • A j

theorem alternatingLinearCombination_skew (A : AlternatingFive F)
    (h : Matrix (Fin 5) (Fin 5) F) (i : Fin 5) :
    (alternatingLinearCombination A.val h i).transpose = -alternatingLinearCombination A.val h i := by
  unfold alternatingLinearCombination
  rw [Matrix.transpose_sum]
  simp_rw [Matrix.transpose_smul,A.property,smul_neg,Finset.sum_neg_distrib]

/-- Congruence in the five-dimensional variable space and left linear
combination in the five-dimensional span of matrices. -/
def AlternatingFive.transform (A : AlternatingFive F)
    (g h : Matrix (Fin 5) (Fin 5) F) : AlternatingFive F :=
  ⟨fun i => g.transpose * alternatingLinearCombination A.val h i * g,fun i => by
    change (g.transpose * alternatingLinearCombination A.val h i * g).transpose = -(g.transpose * alternatingLinearCombination A.val h i * g)
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      alternatingLinearCombination_skew A h i,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]⟩

theorem alternatingLinearCombination_one (A : Fin 5 → Matrix (Fin 5) (Fin 5) F) (i : Fin 5) :
    alternatingLinearCombination A 1 i = A i := by
  unfold alternatingLinearCombination
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem AlternatingFive.transform_one (A : AlternatingFive F) : A.transform 1 1 = A := by
  apply Subtype.ext
  funext i
  simp [transform,alternatingLinearCombination_one]

theorem AlternatingFive.transform_mul (A : AlternatingFive F)
    (g h g' h' : Matrix (Fin 5) (Fin 5) F) :
    (A.transform g h).transform g' h' = A.transform (g*g') (h'*h) := by
  apply Subtype.ext
  funext i
  change g'.transpose * (∑ j, h' i j • (g.transpose * alternatingLinearCombination A.val h j * g)) * g' =
    (g*g').transpose * alternatingLinearCombination A.val (h'*h) i * (g*g')
  have he : (∑ j, h' i j • (g.transpose * alternatingLinearCombination A.val h j * g)) =
      g.transpose * alternatingLinearCombination A.val (h'*h) i * g := by
    have hlin : (∑ j, h' i j • alternatingLinearCombination A.val h j) = alternatingLinearCombination A.val (h'*h) i := by
      unfold alternatingLinearCombination
      simp only [Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
      exact Finset.sum_comm
    simpa only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul] using congrArg (fun B => g.transpose*B*g) hlin
  rw [he,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem alternatingLinearCombination_scalar (A : Fin 5 → Matrix (Fin 5) (Fin 5) F)
    (t : F) (i : Fin 5) :
    alternatingLinearCombination A (t • (1 : Matrix (Fin 5) (Fin 5) F)) i = t • A i := by
  unfold alternatingLinearCombination
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem AlternatingFive.transform_center (A : AlternatingFive F) (t : F) (ht : t ≠ 0) :
    A.transform (t • 1) (t⁻¹^2 • 1) = A := by
  apply Subtype.ext
  funext i
  simp only [transform,alternatingLinearCombination_scalar,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul]
  rw [show t*(t⁻¹^2*(t:F)) = 1 by field_simp,one_smul]

def alternatingDetCharacter (g h : Matrix (Fin 5) (Fin 5) F) : F := g.det^2*h.det

theorem alternatingDetCharacter_mul (g h g' h' : Matrix (Fin 5) (Fin 5) F) :
    alternatingDetCharacter (g*g') (h'*h) =
      alternatingDetCharacter g h * alternatingDetCharacter g' h' := by
  unfold alternatingDetCharacter
  rw [Matrix.det_mul,Matrix.det_mul]
  ring

theorem alternatingDetCharacter_center (t : F) (ht : t ≠ 0) :
    alternatingDetCharacter (t • (1 : Matrix (Fin 5) (Fin 5) F)) (t⁻¹^2 • 1) = 1 := by
  unfold alternatingDetCharacter
  rw [Matrix.det_smul,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one,mul_one]
  field_simp

/-- On the pivot open a₁₂ ≠ 0 the remaining three entries are
determined by the six off-pivot coordinates. -/
theorem pfaffian_pivot_coordinates (a12 : Fˣ)
    (a13 a14 a15 a23 a24 a25 a34 a35 a45 : F) :
    ((a12:F)*a34-a13*a24+a14*a23=0 ∧
     (a12:F)*a35-a13*a25+a15*a23=0 ∧
     (a12:F)*a45-a14*a25+a15*a24=0) ↔
    (a34=(a13*a24-a14*a23)/a12 ∧
     a35=(a13*a25-a15*a23)/a12 ∧
     a45=(a14*a25-a15*a24)/a12) := by
  simp only [eq_div_iff a12.ne_zero]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by linear_combination h1,by linear_combination h2,by linear_combination h3⟩

theorem pfaffian_pivot_all_iff (a12 : Fˣ)
    (a13 a14 a15 a23 a24 a25 a34 a35 a45 : F) :
    ((a12:F)*a34-a13*a24+a14*a23=0 ∧
     (a12:F)*a35-a13*a25+a15*a23=0 ∧
     (a12:F)*a45-a14*a25+a15*a24=0 ∧
      a13*a45-a14*a35+a15*a34=0 ∧ a23*a45-a24*a35+a25*a34=0) ↔
    (a34=(a13*a24-a14*a23)/a12 ∧
     a35=(a13*a25-a15*a23)/a12 ∧
     a45=(a14*a25-a15*a24)/a12) := by
  rw [← pfaffian_pivot_coordinates]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h =>
    ⟨h.1,h.2.1,h.2.2,pfaffian_pivot_suffices a12 _ _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2⟩⟩

end SelmerRank
