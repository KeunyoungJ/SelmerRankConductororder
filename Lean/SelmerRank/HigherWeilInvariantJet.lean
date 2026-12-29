import SelmerRank.HigherWeilJet
import SelmerRank.QuadricInvariantTangent

/-! The strictly differentiable normalized invariant pair. A section
defined near a point automatically gives a right inverse to this
Jacobian there. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
open Matrix TrivSqZeroExt
open scoped Classical Topology

namespace SelmerRank.HigherWeilInvariantJet
open HigherWeilJet

variable {F : Type} [NontriviallyNormedField F] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (a b : F)

def pair (x : Fin (n+1) → F) := ![I.evalA x / a,I.evalB x / b]

def jac (x : Fin (n+1) → F) := diagonal ![a⁻¹,b⁻¹] * invariantJacobian I x

theorem strict (x : Fin (n+1) → F) :
    ∃ L : (Fin (n+1) → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt (pair I a b) L x ∧ ∀ u, L u = jac I a b x *ᵥ u := by
  let p : Fin 2 → RingAt F x :=
    ![constant x a⁻¹ * I.evalA (coordinate x),constant x b⁻¹ * I.evalB (coordinate x)]
  obtain ⟨L,hL,he⟩ := derivative p
  refine ⟨L,?_,?_⟩
  · have h : (fun y i => value y (p i)) = pair I a b := by
      funext y i
      fin_cases i <;> simp [p,pair,map_mul,I.evalA_map,I.evalB_map,div_eq_inv_mul] <;> rfl
    exact h ▸ hL
  · intro u
    have hc : (fun i => dual u (coordinate x i)) = dualVector x u := rfl
    have hd (t : F) : dual u (constant x t) = inl t := rfl
    have h := invariantJacobian_dual I x u
    funext i
    rw [he,jac,←mulVec_mulVec,mulVec_diagonal]
    fin_cases i <;> simp [p,map_mul,I.evalA_map,I.evalB_map,hc,hd,snd_mul,h.1,h.2]

theorem rightInverse (σ : (Fin 2 → F) → Fin (n+1) → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin (n+1) → F)) (hL : HasFDerivAt σ L z)
    (hσ : ∀ᶠ y in 𝓝 z, pair I a b (σ y) = y) :
    jac I a b (σ z) * L.toLinearMap.toMatrix' = 1 := by
  obtain ⟨A,hA,ha⟩ := strict I a b (σ z)
  have h : HasFDerivAt id (A.comp L) z :=
    (hA.hasFDerivAt.comp z hL).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 z] pair I a b ∘ σ from Filter.EventuallyEq.symm hσ)
  have he := h.unique (hasFDerivAt_id z)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [←mulVec_mulVec,LinearMap.toMatrix'_mulVec,←ha,one_mulVec]
  exact DFunLike.congr_fun he _

theorem continuous_pair : Continuous (pair I a b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨_,h,_⟩ := strict I a b x
  exact h.continuousAt

end SelmerRank.HigherWeilInvariantJet
