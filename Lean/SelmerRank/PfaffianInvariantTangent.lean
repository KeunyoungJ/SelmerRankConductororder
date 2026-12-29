import SelmerRank.PfaffianPairNormalization
import SelmerRank.QuadricInvariantTangent

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianTangentMatrix (a : Fin 50→R) : Matrix (Fin 50) (Fin 48) R :=
  fun i j=>eval 0 (pderiv j (pfaffianSLChart a i))

theorem pfaffianSLChart_action_matrix (a : Fin 50→R) (t : Fin 48→R) :
    (fun i=>eval t (pfaffianSLChart a i)) =
      pfaffianActionMatrix
        (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j))))
        (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))) *ᵥ a := by
  funext i
  rw [pfaffianActionMatrix_mulVec]
  have h := pfaffianSLChart_eval₂ (RingHom.id R) a t i
  simpa only [eval₂_id,RingHom.id_apply] using h

theorem pfaffianSLChart_invariant (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair)
    (a : Fin 50→R) (t : Fin 48→R) :
    let b := fun i=>eval t (pfaffianSLChart a i)
    (pfaffianActualInvariantPair hD N).evalA b=(pfaffianActualInvariantPair hD N).evalA a ∧
      (pfaffianActualInvariantPair hD N).evalB b=(pfaffianActualInvariantPair hD N).evalB a := by
  let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))
  have hg : g.det=1 := slChart_det _ _
  have hh : h.det=1 := slChart_det _ _
  have hχ : pfaffianMatrixCharacter g h=1 := by rw [pfaffianMatrixCharacter,hg,hh,one_pow,mul_one]
  have he := pfaffianActualInvariantPair_relative hInv hD N a g h
  dsimp only at he
  rw [hχ,one_pow,one_pow,one_mul,one_mul] at he
  dsimp only
  rw [pfaffianSLChart_action_matrix]
  exact he

theorem pfaffianSLChart_zero_eval {k : Type} [Field k] (a : Fin 50→k) (i : Fin 50) :
    eval 0 (pfaffianSLChart a i)=a i := by
  have he := congrFun (pfaffianSLChart_action_matrix a 0) i
  change eval 0 (pfaffianSLChart a i)=
    (pfaffianActionMatrix (slChart _ (fun _=>0)) (slChart _ (fun _=>0)) *ᵥ a) i at he
  rw [slChart_zero,pfaffianActionMatrix_one_field,one_mulVec] at he
  exact he

theorem pfaffianSLChart_dual_eval {k : Type} [Field k] (a : Fin 50→k) (j : Fin 48) :
    (fun i=>eval (fun l=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0)
      (pfaffianSLChart (fun i=>inlHom k k (a i)) i)) =
      dualVector a (fun i=>pfaffianTangentMatrix a i j) := by
  funext i
  rw [←pfaffianSLChart_coeff_map,eval_map]
  have h := pderiv_zero_eq_dual (pfaffianSLChart a i) j
  have hv : (fun l : Fin 48=>@ite (TrivSqZeroExt k k) (l=j) (Classical.propDecidable (l=j)) (inr 1) 0) =
      (fun l : Fin 48=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0) := by
    funext l
    by_cases he : l=j <;> simp [he]
  rw [hv] at h
  apply TrivSqZeroExt.ext
  · exact h.1.trans (pfaffianSLChart_zero_eval a i)
  · exact h.2

/-- The actual two invariant gradients annihilate every column of the
actual SL chart tangent matrix at every point, including residue points
in positive characteristic. -/
theorem pfaffianInvariantJacobian_tangent {k : Type} [Field k]
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N : PfaffianNormalizedPair) (a : Fin 50→k) :
    invariantJacobian (pfaffianActualInvariantPair hD N) a * pfaffianTangentMatrix a=0 := by
  apply Matrix.ext
  intro i j
  have h := pfaffianSLChart_invariant hInv hD N (fun i=>inlHom k k (a i))
    (fun l=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0)
  dsimp only at h
  rw [pfaffianSLChart_dual_eval] at h
  have he := invariantJacobian_dual (pfaffianActualInvariantPair hD N) a (fun i=>pfaffianTangentMatrix a i j)
  have hA := congrArg TrivSqZeroExt.snd h.1
  have hB := congrArg TrivSqZeroExt.snd h.2
  rw [he.1,←(pfaffianActualInvariantPair hD N).evalA_map (inlHom k k) a] at hA
  rw [he.2,←(pfaffianActualInvariantPair hD N).evalB_map (inlHom k k) a] at hB
  change _=0 at hA hB
  fin_cases i
  · exact hA
  · exact hB

/-- The two actual invariant gradients transform by the inverse
representation matrix. This follows by differentiating the ring
identity in a dual coefficient direction. -/
theorem pfaffianInvariantJacobian_transport
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N : PfaffianNormalizedPair) (a : Fin 50→R) (t : Fin 48→R) :
    let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j)))
    let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))
    let L := pfaffianActionMatrix g h
    invariantJacobian (pfaffianActualInvariantPair hD N) (L *ᵥ a) * L =
      invariantJacobian (pfaffianActualInvariantPair hD N) a := by
  dsimp only
  let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))
  let L := pfaffianActionMatrix g h
  change invariantJacobian (pfaffianActualInvariantPair hD N) (L *ᵥ a) * L=
    invariantJacobian (pfaffianActualInvariantPair hD N) a
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec]
  have he := pfaffianSLChart_invariant hInv hD N (dualVector a v) (fun j=>inlHom R R (t j))
  dsimp only at he
  rw [pfaffianSLChart_action_matrix] at he
  have hmap : L.map (inlHom R R)=pfaffianActionMatrix
      (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>inlHom R R (t (pfaffianChartIndex (Sum.inl j)))))
      (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>inlHom R R (t (pfaffianChartIndex (Sum.inr j))))) := by
    change (pfaffianActionMatrix g h).map (inlHom R R)=_
    rw [pfaffianActionMatrix_map]
    unfold g h
    rw [slChart_map,slChart_map]
  rw [←hmap,inlMatrix_mulVec_dual] at he
  have hA := congrArg TrivSqZeroExt.snd he.1
  have hB := congrArg TrivSqZeroExt.snd he.2
  rw [(invariantJacobian_dual _ _ _).1,(invariantJacobian_dual _ _ _).1] at hA
  rw [(invariantJacobian_dual _ _ _).2,(invariantJacobian_dual _ _ _).2] at hB
  funext i
  fin_cases i
  · exact hA
  · exact hB

end SelmerRank
