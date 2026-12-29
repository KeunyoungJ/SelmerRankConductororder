import SelmerRank.QuarticCosetCharts
import SelmerRank.LocalPolynomialSmooth
import SelmerRank.QuarticSmoothDoubleRoot

set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical

namespace SelmerRank

variable {R : Type} [CommRing R]

def BinaryQuartic.affinePolynomial (f : BinaryQuartic R) : R[X] :=
  C f.a₀*X^4+C f.a₁*X^3+C f.a₂*X^2+C f.a₃*X+C f.a₄

def BinaryQuartic.translate (f : BinaryQuartic R) (a : R) : BinaryQuartic R :=
  f.substitute 1 a 0 1

def BinaryQuartic.criticalDiscriminant (f : BinaryQuartic R) : R :=
  4*f.a₂*f.a₄-f.a₃^2

theorem BinaryQuartic.translate_a4 (f : BinaryQuartic R) (a : R) :
    (f.translate a).a₄=f.affinePolynomial.eval a := by
  simp [BinaryQuartic.translate,BinaryQuartic.substitute,BinaryQuartic.affinePolynomial]

theorem BinaryQuartic.translate_a3 (f : BinaryQuartic R) (a : R) :
    (f.translate a).a₃=f.affinePolynomial.derivative.eval a := by
  simp [BinaryQuartic.translate,BinaryQuartic.substitute,BinaryQuartic.affinePolynomial,
    derivative_add,derivative_mul]
  ring

theorem BinaryQuartic.translate_a2 (f : BinaryQuartic R) (a : R) :
    2*(f.translate a).a₂=f.affinePolynomial.derivative.derivative.eval a := by
  simp [BinaryQuartic.translate,BinaryQuartic.substitute,BinaryQuartic.affinePolynomial,
    derivative_add,derivative_mul]
  ring

theorem BinaryQuartic.translate_add (f : BinaryQuartic R) (a b : R) :
    (f.translate a).translate b=f.translate (a+b) := by
  unfold BinaryQuartic.translate BinaryQuartic.substitute
  congr 1 <;> ring

/-- The critical discriminant changes only by terms with at least
three orders of vanishing when f(a) and f'(a) have orders 2m and m. -/
theorem BinaryQuartic.criticalDiscriminant_translate (f : BinaryQuartic R) (z : R) :
    (f.translate z).criticalDiscriminant-f.criticalDiscriminant =
      f.a₄*z*(12*f.a₁+24*f.a₀*z) +
      f.a₃*z^2*(6*f.a₁+16*f.a₀*z) +
      z^3*(4*f.a₂*f.a₁+(12*f.a₂*f.a₀+3*f.a₁^2)*z+
        12*f.a₀*f.a₁*z^2+8*f.a₀^2*z^3) := by
  unfold BinaryQuartic.criticalDiscriminant BinaryQuartic.translate BinaryQuartic.substitute
  ring

variable {F : Type} [Field F]

omit [CommRing R] in
theorem BinaryQuartic.translate_eq_transform (f : BinaryQuartic F) (a : F) :
    f.translate a=f.transform !![1,a;0,1] := by
  simp [BinaryQuartic.translate,BinaryQuartic.transform,Matrix.det_fin_two_of,BinaryQuartic.scaleCoeffs,
    BinaryQuartic.substitute]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticCritical_translate_close (f : BinaryQuartic (LocalIntegers v)) (z : LocalIntegers v) (m : ℕ)
    (hE : localValuation v (f.a₄:LocalField v)≤residueThreshold (2*m))
    (hD : localValuation v (f.a₃:LocalField v)≤residueThreshold m)
    (hz : localValuation v (z:LocalField v)≤residueThreshold m) :
    localValuation v (↑((f.translate z).criticalDiscriminant-f.criticalDiscriminant):LocalField v)≤
      residueThreshold (3*m) := by
  let A := 12*f.a₁+24*f.a₀*z
  let B := 6*f.a₁+16*f.a₀*z
  let C := 4*f.a₂*f.a₁+(12*f.a₂*f.a₀+3*f.a₁^2)*z+12*f.a₀*f.a₁*z^2+8*f.a₀^2*z^3
  rw [f.criticalDiscriminant_translate]
  change localValuation v ((↑f.a₄:LocalField v)*(z:LocalField v)*(A:LocalField v)+
    (↑f.a₃:LocalField v)*(z:LocalField v)^2*(B:LocalField v)+(z:LocalField v)^3*(C:LocalField v))≤_
  have h₁ : localValuation v ((↑f.a₄:LocalField v)*(z:LocalField v)*(A:LocalField v))≤residueThreshold (3*m) := by
    rw [map_mul,map_mul]
    refine (mul_le_of_le_one_right zero_le A.property).trans ?_
    exact (mul_le_mul hE hz zero_le zero_le).trans_eq (by rw [residueThreshold_mul]; congr 1; omega)
  have h₂ : localValuation v ((↑f.a₃:LocalField v)*(z:LocalField v)^2*(B:LocalField v))≤residueThreshold (3*m) := by
    rw [map_mul,map_mul,map_pow]
    refine (mul_le_of_le_one_right zero_le B.property).trans ?_
    refine (mul_le_mul hD (pow_le_pow_left₀ zero_le hz 2) zero_le zero_le).trans_eq ?_
    rw [residueThreshold_pow,residueThreshold_mul]; congr 1; omega
  have h₃ : localValuation v ((z:LocalField v)^3*(C:LocalField v))≤residueThreshold (3*m) := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_right zero_le C.property).trans ((pow_le_pow_left₀ zero_le hz 3).trans_eq (residueThreshold_pow _ _))
  exact ((localValuation v).map_add _ _).trans (max_le
    (((localValuation v).map_add _ _).trans (max_le h₁ h₂)) h₃)

end SelmerRank
