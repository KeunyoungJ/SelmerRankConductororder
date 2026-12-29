import SelmerRank.PfaffianInvariantTangent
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
theorem pfaffianSLChart_smooth (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (a : Fin 50→k) (t : Fin 48→k)
    (hz : (pfaffianScaledDiscriminantData hD).eval a=0) (hs : ¬(pfaffianScaledDiscriminantData hD).singular a) :
    let b := fun i=>eval t (pfaffianSLChart a i)
    (pfaffianScaledDiscriminantData hD).eval b=0 ∧ ¬(pfaffianScaledDiscriminantData hD).singular b := by
  let b := fun i=>eval t (pfaffianSLChart a i)
  let I := (pfaffianActualInvariantPair hD N)
  let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))
  let L := pfaffianActionMatrix g h
  have hi : I.evalA b=I.evalA a ∧ I.evalB b=I.evalB a :=
    pfaffianSLChart_invariant hInv hD N a t
  have hL : b=L *ᵥ a := pfaffianSLChart_action_matrix a t
  have he : invariantJacobian I b * L=invariantJacobian I a := by
    rw [hL]
    exact pfaffianInvariantJacobian_transport hInv hD N a t
  have hgradA (i : Fin 50) : I.gradA a i = ∑ j,I.gradA b j*L j i := by
    exact (congrFun (congrFun he 0) i).symm
  have hgradB (i : Fin 50) : I.gradB a i = ∑ j,I.gradB b j*L j i := by
    exact (congrFun (congrFun he 1) i).symm
  change (pfaffianScaledDiscriminantData hD).eval b=0 ∧ ¬(pfaffianScaledDiscriminantData hD).singular b
  constructor
  · rw [I.eval_formula,hi.1,hi.2,←I.eval_formula]
    exact hz
  · intro hb
    apply hs
    refine ⟨hz,fun i=>?_⟩
    rw [I.grad_discriminant,hgradA,hgradB]
    have hsum : -16*(12*(I.evalA a)^2*(∑ j,I.gradA b j*L j i)+
        54*I.evalB a*(∑ j,I.gradB b j*L j i))=
        ∑ j,(pfaffianScaledDiscriminantData hD).gradient j b*L j i := by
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
