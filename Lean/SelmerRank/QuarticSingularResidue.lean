import SelmerRank.QuarticGradientRank
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F]

def BinaryQuartic.IsSingularDiscriminant (f : BinaryQuartic F) : Prop :=
  f.discInvariant = 0 ∧ ∀ i : Fin 5, f.gradientDisc i = 0

theorem BinaryQuartic.I_eq_zero_of_disc_J (f : BinaryQuartic F)
    (h₂ : (2:F) ≠ 0) (hΔ : f.discInvariant = 0) (hJ : f.J = 0) : f.I = 0 := by
  unfold BinaryQuartic.discInvariant at hΔ
  rw [hJ,zero_pow (by decide),sub_zero] at hΔ
  have h₄ : (4:F) ≠ 0 := by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero h₂ h₂
  exact (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hΔ).resolve_left h₄)

/-- Eliminating the I derivative from the last two discriminant
derivatives fixes the fourth coefficient when J and the leading
coefficient are nonzero. -/
theorem BinaryQuartic.singular_J_ne_zero_relation (f : BinaryQuartic F)
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hs : f.IsSingularDiscriminant) (hJ : f.J ≠ 0) :
    8*f.a₀^2*f.a₃ = 4*f.a₀*f.a₁*f.a₂-f.a₁^3 := by
  have h₄ := hs.2 4
  have h₃' := hs.2 3
  norm_num [gradientDisc,gradientI,gradientJ] at h₄ h₃'
  have h54 : (54:F) ≠ 0 := by
    rw [show (54:F)=2*3^3 by ring]
    exact mul_ne_zero h₂ (pow_ne_zero _ h₃)
  apply mul_left_cancel₀ (mul_ne_zero h54 hJ)
  linear_combination f.a₁*h₄+4*f.a₀*h₃'

theorem BinaryQuartic.singular_a0_zero_a1_ne_zero (f : BinaryQuartic F)
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hs : f.IsSingularDiscriminant) (ha : f.a₀ = 0) (hb : f.a₁ ≠ 0) :
    f.I = 0 ∧ f.J = 0 := by
  have h := hs.2 4
  change 12*f.I^2*(12*f.a₀)-2*f.J*(72*f.a₀*f.a₂-27*f.a₁^2)=0 at h
  rw [ha] at h
  have h54 : (54:F) ≠ 0 := by
    rw [show (54:F)=2*3^3 by ring]
    exact mul_ne_zero h₂ (pow_ne_zero _ h₃)
  have hJ : f.J = 0 := by
    have he : (54:F)*f.a₁^2*f.J =0 := by linear_combination h
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h54 (pow_ne_zero _ hb))
  exact ⟨f.I_eq_zero_of_disc_J h₂ hs.1 hJ,hJ⟩

/-- With fixed first three coefficients and nonzero leading coefficient,
the I=J=0 locus projects into the roots of this quadratic. -/
def quarticNullPolynomial (a b c : F) : F[X] :=
  C (-(324:F)*a^2)*X^2 + C (324*a*b*c-81*b^3)*X +
    C (-(96:F)*a*c^3+27*b^2*c^2)

theorem quarticNullPolynomial_eval (f : BinaryQuartic F) :
    (quarticNullPolynomial f.a₀ f.a₁ f.a₂).eval f.a₃ =
      12*f.a₀*f.J-(72*f.a₀*f.a₂-27*f.a₁^2)*f.I := by
  simp [quarticNullPolynomial,BinaryQuartic.I,BinaryQuartic.J]
  ring

theorem quarticNullPolynomial_degree_le (a b c : F) :
    (quarticNullPolynomial a b c).natDegree ≤ 2 := by
  unfold quarticNullPolynomial
  refine (natDegree_add_le_of_le (m:=2) (n:=0) ?_ ?_).trans (by decide)
  · refine (natDegree_add_le_of_le (m:=2) (n:=1) ?_ ?_).trans (by decide)
    · exact natDegree_C_mul_X_pow_le _ _
    · simpa only [pow_one] using (natDegree_C_mul_X_pow_le (324*a*b*c-81*b^3) 1)
  · rw [natDegree_C]

theorem quarticNullPolynomial_ne_zero (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (a b c : F) (ha : a ≠ 0) : quarticNullPolynomial a b c ≠ 0 := by
  intro h
  have he := congrArg (fun p : F[X] => p.coeff 2) h
  simp only [quarticNullPolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at he
  norm_num at he
  have h324 : (324:F) ≠ 0 := by
    rw [show (324:F)=2^2*3^4 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  exact he.elim h324 ha

/-- For a fixed first four coefficients, the discriminant as a polynomial
in the last coefficient has degree three when a₀ is nonzero. -/
def quarticLastDisc (a b c d : F) : F[X] :=
  4*(C (12*a)*X+C (-3*b*d+c^2))^3 -
    (C (72*a*c-27*b^2)*X+C (9*b*c*d-27*a*d^2-2*c^3))^2

theorem quarticLastDisc_eval (f : BinaryQuartic F) :
    (quarticLastDisc f.a₀ f.a₁ f.a₂ f.a₃).eval f.a₄ = f.discInvariant := by
  simp [quarticLastDisc,BinaryQuartic.discInvariant,BinaryQuartic.I,BinaryQuartic.J]
  ring

theorem quarticLastDisc_degree_le (a b c d : F) :
    (quarticLastDisc a b c d).natDegree ≤ 3 := by
  have hl (x y : F) : (C x*X+C y).natDegree ≤ 1 := by
    refine (natDegree_add_le_of_le (m:=1) (n:=0) ?_ ?_).trans (by decide)
    · simpa only [pow_one] using (natDegree_C_mul_X_pow_le x 1)
    · rw [natDegree_C]
  unfold quarticLastDisc
  refine (natDegree_sub_le_of_le (m:=3) (n:=2) ?_ ?_).trans (by decide)
  · calc
      _ ≤ (4:F[X]).natDegree + (3:ℕ)*(C (12*a)*X+C (-3*b*d+c^2)).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_left natDegree_pow_le _)
      _ ≤ 3 := by rw [natDegree_ofNat,zero_add]; exact Nat.mul_le_mul_left 3 (hl _ _)
  · exact natDegree_pow_le_of_le 2 (hl _ _)

theorem quarticLastDisc_ne_zero (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (a b c d : F) (ha : a ≠ 0) : quarticLastDisc a b c d ≠ 0 := by
  have h12 : (12:F) ≠ 0 := by rw [show (12:F)=2^2*3 by ring]; exact mul_ne_zero (pow_ne_zero _ h₂) h₃
  have h4 : (4:F) ≠ 0 := by rw [show (4:F)=2^2 by ring]; exact pow_ne_zero _ h₂
  have he : quarticLastDisc a b c d =
      C (4*(12*a)^3)*X^3 +
      (C (12*(12*a)^2*(-3*b*d+c^2)-(72*a*c-27*b^2)^2)*X^2 +
      C (12*(12*a)*(-3*b*d+c^2)^2-2*(72*a*c-27*b^2)*(9*b*c*d-27*a*d^2-2*c^3))*X +
      C (4*(-3*b*d+c^2)^3-(9*b*c*d-27*a*d^2-2*c^3)^2)) := by
    simp only [quarticLastDisc,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
    ring
  intro h
  have hc := congrArg (fun p : F[X] => p.coeff 3) (he.symm.trans h)
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at hc
  norm_num at hc
  exact hc.elim h4 (fun h => h.elim h12 ha)

end SelmerRank
