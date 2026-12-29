import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Polynomial

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

/-- A polynomial family of points on a nonsingular Mordell curve over
a characteristic-zero field is constant. The derivative argument
uses only coprimality and degree inequalities. -/
theorem mordellPolynomial_constant (P Q : F[X]) (d : F) (hd : d≠0)
    (h : P^3-Q^2=C d) : P=C (P.coeff 0) ∧ Q=C (Q.coeff 0) := by
  have hcop : IsCoprime P Q := by
    refine ⟨C d⁻¹*P^2,-C d⁻¹*Q,?_⟩
    calc
      _ = C d⁻¹*(P^3-Q^2) := by ring
      _ = 1 := by rw [h,←C_mul,inv_mul_cancel₀ hd,C_1]
  have hder : (3:F[X])*P^2*P.derivative=(2:F[X])*Q*Q.derivative := by
    have hh := congrArg derivative h
    rw [derivative_sub,derivative_C,sub_eq_zero,derivative_pow,derivative_pow] at hh
    rw [show (3:F[X])=C (3:F) by rw [map_ofNat],show (2:F[X])=C (2:F) by rw [map_ofNat]]
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using hh
  have h₂ : (2:F[X])≠0 := by norm_num
  have h₃ : (3:F[X])≠0 := by norm_num
  have hp : P.derivative=0 := by
    by_contra hP
    have hP₀ : P≠0 := fun hz=>hP (by simp [hz])
    have hQ : Q.derivative≠0 := fun hz=>by
      rw [hz,mul_zero] at hder
      exact (mul_ne_zero (mul_ne_zero h₃ (pow_ne_zero _ hP₀)) hP) hder
    have h₁ : P^2∣Q*Q.derivative := by
      refine ⟨C (2:F)⁻¹*3*P.derivative,?_⟩
      calc
        _ = C (2:F)⁻¹*((2:F[X])*Q*Q.derivative) := by
          rw [show (2:F[X])=C (2:F) by rw [map_ofNat]]
          rw [←mul_assoc,←mul_assoc,←C_mul,inv_mul_cancel₀ (by norm_num),C_1,one_mul]
        _ = _ := by rw [←hder]; ring
    have h₂' : Q∣P*P*P.derivative := by
      refine ⟨C (3:F)⁻¹*2*Q.derivative,?_⟩
      calc
        _ = C (3:F)⁻¹*((3:F[X])*P^2*P.derivative) := by
          rw [show (3:F[X])=C (3:F) by rw [map_ofNat]]
          rw [←mul_assoc,←mul_assoc,←C_mul,inv_mul_cancel₀ (by norm_num),C_1,one_mul,pow_two]
        _ = _ := by rw [hder]; ring
    have hPd : P^2∣Q.derivative := hcop.pow_left.dvd_of_dvd_mul_left h₁
    have hQd : Q∣P.derivative := by
      rw [←pow_two] at h₂'
      exact hcop.symm.pow_right.dvd_of_dvd_mul_left h₂'
    have hdegP := natDegree_le_of_dvd hPd hQ
    have hdegQ := natDegree_le_of_dvd hQd hP
    rw [natDegree_pow,natDegree_derivative] at hdegP
    rw [natDegree_derivative] at hdegQ
    have hpdeg : P.natDegree≠0 := derivative_ne_zero.mp hP
    have hqdeg : Q.natDegree≠0 := derivative_ne_zero.mp hQ
    omega
  have hq : Q.derivative=0 := by
    rw [hp,mul_zero] at hder
    by_contra hne
    have hQ₀ : Q≠0 := fun hz=>hne (by simp [hz])
    exact (mul_ne_zero (mul_ne_zero h₂ hQ₀) hne) hder.symm
  exact ⟨eq_C_of_derivative_eq_zero hp,eq_C_of_derivative_eq_zero hq⟩

end SelmerRank
