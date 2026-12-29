import SelmerRank.CubicWeierstrassTangent

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R ι : Type} [CommRing R] [Fintype ι]

def dualVector (x v : ι→R) (i : ι) : TrivSqZeroExt R R :=
  ⟨x i,v i⟩

omit [Fintype ι] in
theorem eval_dualVector_fst (p : MvPolynomial ι R) (x v : ι→R) :
    (eval₂ (inlHom R R) (dualVector x v) p).fst=eval x p := by
  change (fstHom R R R).toRingHom (eval₂ (inlHom R R) (dualVector x v) p)=_
  rw [hom_eval₂]
  have h : (fstHom R R R).toRingHom.comp (inlHom R R)=RingHom.id R := by ext a; rfl
  rw [h,eval₂_id]
  rfl

/-- Directional differentiation in the actual coordinate ring, with no
division by characteristic-dependent integers. -/
theorem eval_dualVector_snd (p : MvPolynomial ι R) (x v : ι→R) :
    (eval₂ (inlHom R R) (dualVector x v) p).snd =
      ∑ i,eval x (pderiv i p)*v i := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [inlHom]
  | add p q hp hq =>
    simp only [eval₂_add,snd_add,hp,hq,map_add,add_mul,Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [eval₂_mul,eval₂_X,snd_mul,eval_dualVector_fst,hp]
    simp only [MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,smul_eq_mul,
      pderiv_mul,pderiv_X,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib]
    have h₁ : ∑ j,eval x (pderiv j p)*x i*v j = x i*(∑ j,eval x (pderiv j p)*v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h₂ : ∑ j,eval x p*eval x ((Pi.single j (1:MvPolynomial ι R) : ι→MvPolynomial ι R) i)*v j=eval x p*v i := by
      simp only [Pi.single_apply]
      simp [apply_ite,Finset.sum_ite_eq]
    rw [h₁,h₂]
    change eval x p*v i+(∑ j,eval x (pderiv j p)*v j)*x i=_
    ring

end SelmerRank
