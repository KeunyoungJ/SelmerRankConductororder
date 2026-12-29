import SelmerRank.TorusDiscriminantSupport
import SelmerRank.RepresentationDiagonal

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {d : ℕ} {κ : Type} [Fintype κ]

theorem rat_two_zpow_product {ι : Type} (S : Finset ι) (f : ι→ℤ) :
    (∏ i∈S,(2:ℚ)^f i)=(2:ℚ)^(∑ i∈S,f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ (by norm_num : (2:ℚ)≠0)]

/-- Invariance on the rational diagonal at the single parameter 2
forces every monomial of the discriminant to have weight zero. -/
theorem torusWeightZero_of_rational_invariant (P : MvPolynomial (Fin d) ℤ) (w : Fin d→κ→ℤ)
    (hInv : ∀ (l : κ→ℤ) (x : Fin d→ℚ),
      MvPolynomial.eval (fun i=>(2:ℚ)^(torusWeightValue w l i)*x i) (P.map (Int.castRingHom ℚ))=
      MvPolynomial.eval x (P.map (Int.castRingHom ℚ))) :
    TorusWeightZero P w := by
  intro m hm l
  let Q := P.map (Int.castRingHom ℚ)
  let a := fun i=>(2:ℚ)^(torusWeightValue w l i)
  have hQ : matrixSubstitution (Matrix.diagonal a) Q=Q := by
    by_contra h
    have hn : matrixSubstitution (Matrix.diagonal a) Q-Q≠0 := sub_ne_zero.mpr h
    obtain ⟨x,hx⟩ := mvPolynomial_exists_eval_ne_zero _ hn
    rw [map_sub] at hx
    have he : MvPolynomial.eval x (matrixSubstitution (Matrix.diagonal a) Q)=
        MvPolynomial.eval (fun i=>a i*x i) Q := by
      change MvPolynomial.aeval x (bind₁ (matrixLinearForms (Matrix.diagonal a)) Q)=_
      rw [MvPolynomial.aeval_bind₁]
      simp [matrixLinearForms_diagonal,MvPolynomial.aeval_eq_eval]
    rw [he,hInv l x,sub_self] at hx
    exact hx rfl
  have he := congrArg (fun p : MvPolynomial (Fin d) ℚ=>p.coeff m) hQ
  rw [matrixSubstitution_diagonal_coeff] at he
  have hcoeff : Q.coeff m≠0 := by
    unfold Q
    rw [MvPolynomial.coeff_map]
    exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
  have hprod : ∏ i∈m.support,a i^(m i)=1 := by
    apply mul_right_cancel₀ hcoeff
    simpa only [one_mul] using he
  have hp : (∏ i∈m.support,a i^(m i))=(2:ℚ)^(∑ i∈m.support,(m i:ℤ)*torusWeightValue w l i) := by
    rw [← rat_two_zpow_product]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [a]
    rw [← zpow_natCast,← _root_.zpow_mul,mul_comm]
  rw [hp] at hprod
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0:ℚ)≤2) (by norm_num)).mp hprod

end SelmerRank
