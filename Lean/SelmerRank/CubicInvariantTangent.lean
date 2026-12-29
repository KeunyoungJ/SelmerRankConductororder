import SelmerRank.CubicChartLinear
import SelmerRank.CubicChartInvariants
import SelmerRank.QuadricInvariantTangent

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]
variable {K : Type} [Field K] [NumberField K]

def cubicTangentMatrix (a : Fin 10→R) : Matrix (Fin 10) (Fin 8) R :=
  fun i j=>eval 0 (pderiv j (cubicSLChart a i))

theorem cubicSLChart_dual_eval {k : Type} [Field k] (a : Fin 10→k) (j : Fin 8) :
    (fun i=>eval (fun l=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0)
      (cubicSLChart (fun i=>inlHom k k (a i)) i)) =
      dualVector a (fun i=>cubicTangentMatrix a i j) := by
  funext i
  rw [←cubicSLChart_coeff_map,eval_map]
  have h := pderiv_zero_eq_dual (cubicSLChart a i) j
  have hv : (fun l : Fin 8=>@ite (TrivSqZeroExt k k) (l=j) (Classical.propDecidable (l=j)) (inr 1) 0) =
      (fun l=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0) := by
    funext l
    by_cases he : l=j <;> simp [he]
  rw [hv] at h
  apply TrivSqZeroExt.ext
  · exact h.1.trans (cubicSLChart_zero_eval a i)
  · exact h.2

theorem cubicInvariantJacobian_tangent (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    {k : Type} [Field k] (a : Fin 10→k) :
    invariantJacobian ternaryCubicExplicitInvariantPair a * cubicTangentMatrix a=0 := by
  apply Matrix.ext
  intro i j
  have h := cubicSLChart_invariant v hInv (fun i=>inlHom k k (a i))
    (fun l=>if l=j then (inr (1:k) : TrivSqZeroExt k k) else 0)
  dsimp only at h
  rw [cubicSLChart_dual_eval] at h
  have he := invariantJacobian_dual ternaryCubicExplicitInvariantPair a (fun i=>cubicTangentMatrix a i j)
  have hA := congrArg TrivSqZeroExt.snd h.1
  have hB := congrArg TrivSqZeroExt.snd h.2
  rw [he.1,←ternaryCubicExplicitInvariantPair.evalA_map (inlHom k k) a] at hA
  rw [he.2,←ternaryCubicExplicitInvariantPair.evalB_map (inlHom k k) a] at hB
  change _=0 at hA hB
  fin_cases i
  · exact hA
  · exact hB

/-- Actual cubic invariant gradient transport is the derivative of
the ring-wide invariant preservation under the actual SL chart. -/
theorem cubicInvariantJacobian_transport (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (a : Fin 10→R) (t : Fin 8→R) :
    let g := slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j))
    let L := cubicActionMatrix g
    invariantJacobian ternaryCubicExplicitInvariantPair (L *ᵥ a) * L =
      invariantJacobian ternaryCubicExplicitInvariantPair a := by
  dsimp only
  let g := slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j))
  let L := cubicActionMatrix g
  change invariantJacobian ternaryCubicExplicitInvariantPair (L *ᵥ a) * L=
    invariantJacobian ternaryCubicExplicitInvariantPair a
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [←mulVec_mulVec]
  have h := cubicSLChart_invariant v hInv (dualVector a w) (fun j=>inlHom R R (t j))
  dsimp only at h
  rw [cubicSLChart_action_matrix] at h
  have hmap : L.map (inlHom R R)=cubicActionMatrix
      (slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>inlHom R R (t (cubicChartIndex j)))) := by
    change (cubicActionMatrix g).map (inlHom R R)=_
    rw [cubicActionMatrix_map]
    unfold g
    rw [slChart_map]
  rw [←hmap,inlMatrix_mulVec_dual] at h
  have hA := congrArg TrivSqZeroExt.snd h.1
  have hB := congrArg TrivSqZeroExt.snd h.2
  rw [(invariantJacobian_dual _ _ _).1,(invariantJacobian_dual _ _ _).1] at hA
  rw [(invariantJacobian_dual _ _ _).2,(invariantJacobian_dual _ _ _).2] at hB
  funext i
  fin_cases i
  · exact hA
  · exact hB

end SelmerRank
