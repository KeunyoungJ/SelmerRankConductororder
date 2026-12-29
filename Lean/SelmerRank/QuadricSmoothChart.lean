import SelmerRank.QuadricInvariantTangent
import SelmerRank.InvariantFiberGradient

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {k : Type} [Field k]

/-- Smoothness of the actual discriminant divisor is preserved by the
actual polynomial action chart. -/
theorem quadricSLChart_smooth (a : Fin 20→k) (t : Fin 18→k)
    (hz : quadricDeltaStarData.eval a=0) (hs : ¬quadricDeltaStarData.singular a) :
    let b := fun i=>eval t (quadricSLChart a i)
    quadricDeltaStarData.eval b=0 ∧ ¬quadricDeltaStarData.singular b := by
  let b := fun i=>eval t (quadricSLChart a i)
  let I := quadricDeltaStarInvariantPair
  let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j)))
  let L := quadricActionMatrix g h
  have hi : I.evalA b=I.evalA a ∧ I.evalB b=I.evalB a :=
    quadricSLChart_invariant a t
  have hL : b=L *ᵥ a := quadricSLChart_action_matrix a t
  have he : invariantJacobian I b * L=invariantJacobian I a := by
    rw [hL]
    exact quadricInvariantJacobian_transport a t
  have hgradA (i : Fin 20) : I.gradA a i = ∑ j,I.gradA b j*L j i := by
    exact (congrFun (congrFun he 0) i).symm
  have hgradB (i : Fin 20) : I.gradB a i = ∑ j,I.gradB b j*L j i := by
    exact (congrFun (congrFun he 1) i).symm
  change quadricDeltaStarData.eval b=0 ∧ ¬quadricDeltaStarData.singular b
  constructor
  · rw [I.eval_formula,hi.1,hi.2,←I.eval_formula]
    exact hz
  · intro hb
    apply hs
    refine ⟨hz,fun i=>?_⟩
    rw [I.grad_discriminant,hgradA,hgradB]
    have hsum : -16*(12*(I.evalA a)^2*(∑ j,I.gradA b j*L j i)+
        54*I.evalB a*(∑ j,I.gradB b j*L j i))=
        ∑ j,quadricDeltaStarData.gradient j b*L j i := by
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
