import SelmerRank.HigherInertiaSpectral

/-! Finite-level inertia restriction via the spectral valuation
and the profinite lift of global integral inertia. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

attribute [local instance] inertiaNormedField inertiaNormedAlgebra inertiaUltra

theorem inertia_restriction_direct (K : Type) [Field K] [NumberField K] :
    InertiaRestrictionInput K := by
  intro L hL hGal v
  let i := finitePlaceEmbedding v
  let q := inertiaPrime i
  let : q.IsPrime := inertia_prime_isPrime i
  refine ⟨q.under (𝓞 L),inferInstance,inertia_prime_above i v (inertia_ground_norm v i) L,?_⟩
  intro σ
  obtain ⟨τ,hτ,he⟩ := inertia_global_lift L q σ
  obtain ⟨g,hg⟩ := inertia_fixed_image v i τ hτ
  have hn (x : AlgebraicClosure (LocalField v)) : ‖g x‖ = ‖x‖ :=
    (spectralNorm_eq_of_equiv g x).symm
  let A : AboveCompletion v := ⟨_,inertia_above_completion v⟩
  refine ⟨A,⟨_,inertia_local_mem v i g hn (hg.symm ▸ hτ)⟩,?_⟩
  change (restriction i g).restrictNormal L = _
  rw [hg]
  exact he

end SelmerRank.HigherRecord

