import SelmerRank.QuadricChartLinear
import SelmerRank.InvariantDualDerivative

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def quadricTangentMatrix (a : Fin 20→R) : Matrix (Fin 20) (Fin 18) R :=
  fun i j=>eval 0 (pderiv j (quadricSLChart a i))

def invariantJacobian {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (a : Fin (n+1)→R) :
    Matrix (Fin 2) (Fin (n+1)) R :=
  fun i j=>eval a (pderiv j ((if i=0 then I.A else I.B).map (Int.castRingHom R)))

theorem invariantJacobian_dual {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (a v : Fin (n+1)→R) :
    (I.evalA (dualVector a v)).snd=(invariantJacobian I a *ᵥ v) 0 ∧
      (I.evalB (dualVector a v)).snd=(invariantJacobian I a *ᵥ v) 1 := by
  have hcast : (inlHom R R).comp (Int.castRingHom R)=Int.castRingHom (TrivSqZeroExt R R) :=
    Subsingleton.elim _ _
  constructor
  · unfold IntegralInvariantDiscriminant.evalA
    rw [←eval₂_eq_eval_map,←hcast,←eval₂_map,eval_dualVector_snd]
    simp [invariantJacobian,Matrix.mulVec,dotProduct]
  · unfold IntegralInvariantDiscriminant.evalB
    rw [←eval₂_eq_eval_map,←hcast,←eval₂_map,eval_dualVector_snd]
    simp [invariantJacobian,Matrix.mulVec,dotProduct]

theorem quadricSLChart_action_matrix (a : Fin 20→R) (t : Fin 18→R) :
    (fun i=>eval t (quadricSLChart a i)) =
      quadricActionMatrix
        (slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j))))
        (slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j)))) *ᵥ a := by
  funext i
  rw [quadricActionMatrix_mulVec]
  have h := quadricSLChart_eval₂ (RingHom.id R) a t i
  simpa only [eval₂_id,RingHom.id_apply] using h

theorem quadricSLChart_zero_eval {k : Type} [Field k] (a : Fin 20→k) (i : Fin 20) :
    eval 0 (quadricSLChart a i)=a i := by
  have he := congrFun (quadricSLChart_action_matrix a 0) i
  change eval 0 (quadricSLChart a i)=
    (quadricActionMatrix (slChart _ (fun _=>0)) (slChart _ (fun _=>0)) *ᵥ a) i at he
  rw [slChart_zero,slChart_zero,quadricActionMatrix_one_field,one_mulVec] at he
  exact he

theorem quadricSLChart_dual_eval {k : Type} [Field k] (a : Fin 20→k) (j : Fin 18) :
    (fun i=>eval (fun l=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0)
      (quadricSLChart (fun i=>inlHom k k (a i)) i)) =
      dualVector a (fun i=>quadricTangentMatrix a i j) := by
  funext i
  rw [←quadricSLChart_coeff_map,eval_map]
  have h := pderiv_zero_eq_dual (quadricSLChart a i) j
  have hv : (fun l : Fin 18=>@ite (TrivSqZeroExt k k) (l=j) (Classical.propDecidable (l=j)) (inr 1) 0) =
      (fun l : Fin 18=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0) := by
    funext l
    by_cases he : l=j <;> simp [he]
  rw [hv] at h
  apply TrivSqZeroExt.ext
  · exact h.1.trans (quadricSLChart_zero_eval a i)
  · exact h.2

/-- The actual two invariant gradients annihilate every column of the
actual SL chart tangent matrix at every point, including residue points
in positive characteristic. -/
theorem quadricInvariantJacobian_tangent {k : Type} [Field k] (a : Fin 20→k) :
    invariantJacobian quadricDeltaStarInvariantPair a * quadricTangentMatrix a=0 := by
  apply Matrix.ext
  intro i j
  have h := quadricSLChart_invariant (fun i=>inlHom k k (a i))
    (fun l=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0)
  dsimp only at h
  rw [quadricSLChart_dual_eval] at h
  have he := invariantJacobian_dual quadricDeltaStarInvariantPair a (fun i=>quadricTangentMatrix a i j)
  have hA := congrArg TrivSqZeroExt.snd h.1
  have hB := congrArg TrivSqZeroExt.snd h.2
  rw [he.1,←quadricDeltaStarInvariantPair.evalA_map (inlHom k k) a] at hA
  rw [he.2,←quadricDeltaStarInvariantPair.evalB_map (inlHom k k) a] at hB
  change _=0 at hA hB
  fin_cases i
  · exact hA
  · exact hB

theorem inlMatrix_mulVec_dual {ι J : Type} [Fintype J]
    (L : Matrix ι J R) (a v : J→R) :
    L.map (inlHom R R) *ᵥ dualVector a v = dualVector (L *ᵥ a) (L *ᵥ v) := by
  funext i
  apply TrivSqZeroExt.ext
  · simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,TrivSqZeroExt.fst_sum,TrivSqZeroExt.fst_mul]
    rfl
  · simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (inl (L i j) : TrivSqZeroExt R R).fst*v j+
      (inl (L i j) : TrivSqZeroExt R R).snd*a j=L i j*v j
    rw [fst_inl,snd_inl,zero_mul,add_zero]

/-- The two actual invariant gradients transform by the inverse
representation matrix. This follows by differentiating the ring
identity in a dual coefficient direction. -/
theorem quadricInvariantJacobian_transport (a : Fin 20→R) (t : Fin 18→R) :
    let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j)))
    let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j)))
    let L := quadricActionMatrix g h
    invariantJacobian quadricDeltaStarInvariantPair (L *ᵥ a) * L =
      invariantJacobian quadricDeltaStarInvariantPair a := by
  dsimp only
  let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j)))
  let L := quadricActionMatrix g h
  change invariantJacobian quadricDeltaStarInvariantPair (L *ᵥ a) * L=
    invariantJacobian quadricDeltaStarInvariantPair a
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec]
  have he := quadricSLChart_invariant (dualVector a v) (fun j=>inlHom R R (t j))
  dsimp only at he
  rw [quadricSLChart_action_matrix] at he
  have hmap : L.map (inlHom R R)=quadricActionMatrix
      (slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>inlHom R R (t (quadricChartIndex (Sum.inl j)))))
      (slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>inlHom R R (t (quadricChartIndex (Sum.inr j))))) := by
    change (quadricActionMatrix g h).map (inlHom R R)=_
    rw [quadricActionMatrix_map]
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
