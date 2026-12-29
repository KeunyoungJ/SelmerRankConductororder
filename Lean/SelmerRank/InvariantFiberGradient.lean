import SelmerRank.DiscriminantInvariantPair
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial
open scoped Classical

namespace SelmerRank
namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)
variable {k : Type} [Field k]

def gradA (x : Fin (n+1)→k) (i : Fin (n+1)) :=
  eval x (pderiv i (I.A.map (Int.castRingHom k)))
def gradB (x : Fin (n+1)→k) (i : Fin (n+1)) :=
  eval x (pderiv i (I.B.map (Int.castRingHom k)))

theorem grad_discriminant (x : Fin (n+1)→k) (i : Fin (n+1)) :
    D.gradient i x = -16*(12*(I.evalA x)^2*I.gradA x i+54*I.evalB x*I.gradB x i) := by
  unfold HomogeneousDiscriminant.gradient HomogeneousDiscriminant.poly
  rw [I.disc_formula]
  simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,pderiv_mul,pderiv_pow]
  have h (m : ℕ) : pderiv i (m:MvPolynomial (Fin (n+1)) k)=0 := Derivation.map_natCast _ _
  have h16 : pderiv i (16:MvPolynomial (Fin (n+1)) k)=0 := h 16
  have h4 : pderiv i (4:MvPolynomial (Fin (n+1)) k)=0 := h 4
  have h27 : pderiv i (27:MvPolynomial (Fin (n+1)) k)=0 := h 27
  simp [h16,h4,h27,gradA,gradB,evalA,evalB]
  ring_nf
  simp

/-- Smooth points of the discriminant divisor have a nonzero
two-by-two invariant Jacobian minor. Homogeneity is explicit here:
it must hold for the actual integral invariant polynomials. -/
theorem smoothInvariant_minor (d : ℕ) (hd : (d:k)≠0)
    (hA : I.A.IsHomogeneous (2*d)) (hB : I.B.IsHomogeneous (3*d))
    (h₂ : (2:k)≠0) (h₃ : (3:k)≠0)
    (x : Fin (n+1)→k) (hz : D.eval x=0) (hs : ¬D.singular x) :
    ∃ i j : Fin (n+1), I.gradA x i*I.gradB x j-I.gradA x j*I.gradB x i≠0 := by
  let A := I.evalA x
  let B := I.evalB x
  have ⟨ha,hb⟩ := I.invariants_nonzero_of_smooth_zero h₂ h₃ x hz hs
  have heA : (∑ i,x i*I.gradA x i)=(2:k)*d*A := by
    have h := congrArg (eval x) ((hA.map (Int.castRingHom k)).sum_X_mul_pderiv)
    simpa [A,gradA,evalA,Nat.cast_mul,nsmul_eq_mul] using h
  have heB : (∑ i,x i*I.gradB x i)=(3:k)*d*B := by
    have h := congrArg (eval x) ((hB.map (Int.castRingHom k)).sum_X_mul_pderiv)
    simpa [B,gradB,evalB,Nat.cast_mul,nsmul_eq_mul] using h
  by_contra! hh
  apply hs
  refine ⟨hz,fun i=>?_⟩
  have hs₁ : ∑ j,x j*(I.gradA x i*I.gradB x j-I.gradA x j*I.gradB x i)=0 := by
    simp [hh]
  have hr : ∑ j,x j*(I.gradA x i*I.gradB x j-I.gradA x j*I.gradB x i)=
      I.gradA x i*(∑ j,x j*I.gradB x j)-I.gradB x i*(∑ j,x j*I.gradA x j) := by
    simp only [Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  rw [hr,heA,heB] at hs₁
  have hr₂ : (d:k)*(3*B*I.gradA x i-2*A*I.gradB x i)=0 := by
    linear_combination hs₁
  have hdep := (mul_eq_zero.mp hr₂).resolve_left hd
  have h16 : (-16:k)≠0 := by
    rw [neg_ne_zero,show (16:k)=2^4 by ring]; exact pow_ne_zero _ h₂
  rw [I.eval_formula] at hz
  have hcurve : 4*A^3+27*B^2=0 := (mul_eq_zero.mp hz).resolve_left h16
  have hgrad : 2*A*(12*A^2*I.gradA x i+54*B*I.gradB x i)=0 := by
    linear_combination 6*I.gradA x i*hcurve-54*B*hdep
  rw [I.grad_discriminant]
  have hh' := (mul_eq_zero.mp hgrad).resolve_left (mul_ne_zero h₂ ha)
  change (-16:k)*(12*A^2*I.gradA x i+54*B*I.gradB x i)=0
  rw [hh',mul_zero]

end IntegralInvariantDiscriminant
end SelmerRank
