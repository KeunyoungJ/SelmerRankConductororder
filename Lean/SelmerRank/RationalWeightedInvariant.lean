import SelmerRank.TorusWeightInvariant
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {n : ℕ}

/-- One rational torus parameter determines the weighted support of a
polynomial transforming by a character. -/
theorem weightedHomogeneous_of_rational_scale (P : MvPolynomial (Fin n) ℤ)
    (w : Fin n→ℕ) (e : ℕ)
    (he : ∀ x : Fin n→ℚ,
      eval (fun i=>(2:ℚ)^w i*x i) (P.map (Int.castRingHom ℚ))=
        (2:ℚ)^e*eval x (P.map (Int.castRingHom ℚ))) :
    P.IsWeightedHomogeneous w e := by
  intro m hm
  let Q := P.map (Int.castRingHom ℚ)
  let a := fun i=>(2:ℚ)^w i
  have hQ : matrixSubstitution (Matrix.diagonal a) Q=C ((2:ℚ)^e)*Q := by
    by_contra h
    have hn : matrixSubstitution (Matrix.diagonal a) Q-C ((2:ℚ)^e)*Q≠0 := sub_ne_zero.mpr h
    obtain ⟨x,hx⟩ := mvPolynomial_exists_eval_ne_zero _ hn
    rw [map_sub,map_mul,eval_C] at hx
    have h : eval x (matrixSubstitution (Matrix.diagonal a) Q)=eval (fun i=>a i*x i) Q := by
      change aeval x (bind₁ (matrixLinearForms (Matrix.diagonal a)) Q)=_
      rw [MvPolynomial.aeval_bind₁]
      simp [matrixLinearForms_diagonal,MvPolynomial.aeval_eq_eval]
    rw [h,he x,sub_self] at hx
    exact hx rfl
  have hcoeff : Q.coeff m≠0 := by
    unfold Q
    rw [MvPolynomial.coeff_map]
    exact Int.cast_ne_zero.mpr hm
  have hh := congrArg (fun p : MvPolynomial (Fin n) ℚ=>p.coeff m) hQ
  rw [matrixSubstitution_diagonal_coeff,coeff_C_mul] at hh
  have hp : ∏ i∈m.support,a i^(m i)=(2:ℚ)^e := mul_right_cancel₀ hcoeff hh
  have hw : (∏ i∈m.support,a i^(m i))=(2:ℚ)^(Finsupp.weight w m) := by
    rw [Finsupp.weight_apply,Finsupp.sum]
    simp only [nsmul_eq_mul]
    rw [←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [a]
    rw [←pow_mul,mul_comm]
  rw [hw] at hp
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective hp

end SelmerRank
