import SelmerRank.CubicInvariantTangent
import SelmerRank.InvariantFiberGradient

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {k : Type} [Field k]

variable {K : Type} [Field K] [NumberField K]

/-- Smoothness of the actual discriminant divisor is preserved by the
actual polynomial action chart. -/
theorem cubicSLChart_smooth (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀) (a : Fin 10→k) (t : Fin 8→k)
    (hz : ternaryCubicDeltaStarData.eval a=0) (hs : ¬ternaryCubicDeltaStarData.singular a) :
    let b := fun i=>eval t (cubicSLChart a i)
    ternaryCubicDeltaStarData.eval b=0 ∧ ¬ternaryCubicDeltaStarData.singular b := by
  let b := fun i=>eval t (cubicSLChart a i)
  let I := ternaryCubicExplicitInvariantPair
  let g := slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j))
  let L := cubicActionMatrix g
  have hi : I.evalA b=I.evalA a ∧ I.evalB b=I.evalB a :=
    cubicSLChart_invariant v₀ hInv a t
  have hL : b=L *ᵥ a := cubicSLChart_action_matrix a t
  have he : invariantJacobian I b * L=invariantJacobian I a := by
    rw [hL]
    exact cubicInvariantJacobian_transport v₀ hInv a t
  have hgradA (i : Fin 10) : I.gradA a i = ∑ j,I.gradA b j*L j i := by
    exact (congrFun (congrFun he 0) i).symm
  have hgradB (i : Fin 10) : I.gradB a i = ∑ j,I.gradB b j*L j i := by
    exact (congrFun (congrFun he 1) i).symm
  change ternaryCubicDeltaStarData.eval b=0 ∧ ¬ternaryCubicDeltaStarData.singular b
  constructor
  · rw [I.eval_formula,hi.1,hi.2,←I.eval_formula]
    exact hz
  · intro hb
    apply hs
    refine ⟨hz,fun i=>?_⟩
    rw [I.grad_discriminant,hgradA,hgradB]
    have hsum : -16*(12*(I.evalA a)^2*(∑ j,I.gradA b j*L j i)+
        54*I.evalB a*(∑ j,I.gradB b j*L j i))=
        ∑ j,ternaryCubicDeltaStarData.gradient j b*L j i := by
      simp_rw [I.grad_discriminant,hi.1,hi.2,Finset.mul_sum,←Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    apply Finset.sum_eq_zero
    intro j _
    rw [hb.2 j,zero_mul]

end SelmerRank
