import SelmerRank.DiscriminantSignScale

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem ternaryCubicInvariantPair_idealFactors (h : FisherCubicIntegralInvariantsInput)
    (hC : LocalConductorInput K) :
    ∃ I : IntegralInvariantDiscriminant ternaryCubicDeltaStarData,
      ∀ (x : Fin 10→𝓞 K) (hx : ternaryCubicDeltaStarData.eval x≠0),
        (I.integralContentOfVector x hx)^12∣(ternaryCubicDeltaStarData.badIdeal x).val ∧
        ternaryCubicDeltaStarData.squareDiscIdeal x∣(ternaryCubicDeltaStarData.badIdeal x).val*
          conductorQuotientIdeal hC (pairClass (I.pairOfVector x hx))^2 := by
  obtain ⟨I⟩ := ternaryCubicDeltaStarInvariantPair h
  refine ⟨I,fun x hx=>⟨I.integralContentOfVector_pow_dvd_badIdeal x hx,
    I.squareDiscIdeal_dvd_bad_mul_quotient_sq hC x hx ?_⟩⟩
  intro v hv h6
  exact hv (ternaryCubicDiscriminantData.scale_exceptional_wild (-157464) (by decide) (by decide) v h6)

theorem pfaffianInvariantPair_idealFactors (hD : FisherPfaffianDiscriminantInput)
    (h : FisherPfaffianIntegralInvariantsInput) (hC : LocalConductorInput K) :
    ∃ (s : ℤ) (hs : s=1∨s= -1)
      (I : IntegralInvariantDiscriminant ((pfaffianScaledDiscriminantData hD).scale s (invariantSign_ne_zero hs))),
      ∀ (x : Fin 50→𝓞 K)
        (hx : ((pfaffianScaledDiscriminantData hD).scale s (invariantSign_ne_zero hs)).eval x≠0),
        (I.integralContentOfVector x hx)^12∣((pfaffianScaledDiscriminantData hD).badIdeal x).val ∧
        (pfaffianScaledDiscriminantData hD).squareDiscIdeal x∣((pfaffianScaledDiscriminantData hD).badIdeal x).val*
          conductorQuotientIdeal hC (pairClass (I.pairOfVector x hx))^2 := by
  obtain ⟨s,hs,⟨I⟩⟩ := pfaffianDeltaStarInvariantPair hD h
  refine ⟨s,hs,I,?_⟩
  intro x hx
  have hb := (pfaffianScaledDiscriminantData hD).signScale_badIdeal s hs x
  have hsq := (pfaffianScaledDiscriminantData hD).signScale_squareDiscIdeal s hs x
  refine ⟨?_,?_⟩
  · rw [← hb]
    exact I.integralContentOfVector_pow_dvd_badIdeal x hx
  · rw [← hb,← hsq]
    apply I.squareDiscIdeal_dvd_bad_mul_quotient_sq hC x hx
    intro v hv h6
    rw [(pfaffianScaledDiscriminantData hD).signScale_exceptionalPlaces s hs] at hv
    exact hv ((pfaffianDiscriminantData hD).scale_exceptional_wild 68024448 (by decide) (by decide) v h6)

end SelmerRank
