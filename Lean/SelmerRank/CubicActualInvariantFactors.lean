import SelmerRank.TernaryCubicInvariantIdentity
import SelmerRank.TernaryCubicInvariantHomogeneous
import SelmerRank.HigherInvariantIdealFactors
import SelmerRank.InvariantFiberCount

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The actual degree-four and degree-six polynomials supply the
previous cubic ideal-factor result without any invariant existence
input. -/
theorem ternaryCubicExplicitInvariantPair_idealFactors (hC : LocalConductorInput K)
    (x : Fin 10→𝓞 K) (hx : ternaryCubicDeltaStarData.eval x≠0) :
    (ternaryCubicExplicitInvariantPair.integralContentOfVector x hx)^12∣
      (ternaryCubicDeltaStarData.badIdeal x).val ∧
    ternaryCubicDeltaStarData.squareDiscIdeal x∣(ternaryCubicDeltaStarData.badIdeal x).val*
      conductorQuotientIdeal hC (pairClass (ternaryCubicExplicitInvariantPair.pairOfVector x hx))^2 := by
  refine ⟨ternaryCubicExplicitInvariantPair.integralContentOfVector_pow_dvd_badIdeal x hx,
    ternaryCubicExplicitInvariantPair.squareDiscIdeal_dvd_bad_mul_quotient_sq hC x hx ?_⟩
  intro v hv h6
  exact hv (ternaryCubicDiscriminantData.scale_exceptional_wild (-157464) (by decide) (by decide) v h6)

theorem ternaryCubic_smoothInvariantFiber_count :
    ∃ M : ℕ,∀ {k : Type} [Field k] [Fintype k],
      (2:k)≠0 → (3:k)≠0 → ∀ (a b : k) (S : Finset (Fin 10→k)),
      (∀ x∈S,ternaryCubicExplicitInvariantPair.evalA x=a ∧ ternaryCubicExplicitInvariantPair.evalB x=b) →
      (∀ x∈S,ternaryCubicDeltaStarData.eval x=0 ∧ ¬ternaryCubicDeltaStarData.singular x) →
      S.card≤M*(Fintype.card k)^8 := by
  obtain ⟨M,hM⟩ := ternaryCubicExplicitInvariantPair.smoothInvariantFiber_count 2
    ternaryCubicAStar_homogeneous ternaryCubicBStar_homogeneous
  refine ⟨M,fun {k} _ _ h₂ h₃ a b S hS hreg=>?_⟩
  exact hM h₂ h₂ h₃ a b S hS hreg

end SelmerRank
