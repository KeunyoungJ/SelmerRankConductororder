import SelmerRank.HigherFiniteProduct

/-! The higher local weights give finite product measures bounded
by the invariant Haar measure on the prescribed content. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherLocalComparison
open HigherRecord HigherWeilNormalized HigherLocalModels WeilPairAction HigherWeilLocalFactor
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] (a : IntegralContent K)
local instance productFinite (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilLocal QuadricLocalHaar QuadricWeilCalibration
variable (v : FinitePrime K)

theorem measurable_four :
    Measurable (fun x => ENNReal.ofReal (localFour v a x)) := by
  have h := HigherWeilMultiplicity.measurable v (four (LocalField v)) (groupU v) (groupHaar v)
    (ENNReal.ofReal (groupVolume v)) (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
    ENNReal.ofReal_ne_top HigherSiegel.four_matrix HigherWeilRepresentation.four_act
    (HigherWeilArrivalMeasure.four_mass v)
  simp_rw [density_four v a]
  exact (h.inv.indicator (open_four v _).measurableSet).comp (cast_open v 20).continuous.measurable

theorem product_four (hM : MattuckInput K)
    (hg : ∀ (v : FinitePrime K), ∀ x ∈ saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat,
      ∃ (g : QuadricWeilGroup.GroupFour (AlgebraicClosure (LocalField v)))
        (z : Fin 2 → AlgebraicClosure (LocalField v)),
        (four _).act g (sectionFour z) = algebraMap (LocalField v) _ ∘ x)
    (hc : ∀ v, Bound v (four (LocalField v)) invFour
      (saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat) 4
      (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    Measure.map (pairMap (fun v => invFour ∘ castIntegral v 20))
        ((vectorLaw K 20).withDensity (infiniteProductDensity (fun v x => ENNReal.ofReal (localFour v a x)))) ≤
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite sectionJacobian 4 v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  refine product_upper _ _ (fun v => ?_) (fun v => measurable_four a v) (fun v x => ?_)
    sectionJacobian 4 sectionJacobian_ne (by decide) a
    (fun v => push_four v _ a hM (hg v) (hc v))
  · exact (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair 331776 191102976).measurable.comp
      (cast_open v 20).continuous.measurable
  · rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (placeWeight_range _ _ _ _ _ _).2

end Four
section Five
open PfaffianWeilLocal PfaffianLocalHaar PfaffianWeilSection
variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (v : FinitePrime K)
include hInv in

theorem measurable_five :
    Measurable (fun x => ENNReal.ofReal (localFive v hD N₀ a x)) := by
  have h := HigherWeilMultiplicity.measurable v (five (LocalField v)) (groupU v) (groupHaar v)
    (ENNReal.ofReal (groupVolume v)) (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
    ENNReal.ofReal_ne_top HigherSiegel.five_matrix HigherWeilRepresentation.five_act
    (HigherWeilArrivalMeasure.five_mass v)
  simp_rw [density_five v hInv hD N₀ a]
  exact (h.inv.indicator (open_five v hInv hD N₀ _).measurableSet).comp (cast_open v 50).continuous.measurable

include hInv in
theorem product_five (hM : MattuckInput K)
    (hg : ∀ (v : FinitePrime K), ∀ x ∈ saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat,
      ∃ (g : PfaffianWeilGroup.GroupFive (AlgebraicClosure (LocalField v)))
        (z : Fin 2 → AlgebraicClosure (LocalField v)),
        (five _).act g (sectionFive z) = algebraMap (LocalField v) _ ∘ x)
    (hc : ∀ v, Bound v (five (LocalField v)) (invFive hD N₀)
      (saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat) 5
      (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    Measure.map (pairMap (fun v => (invFive hD N₀) ∘ castIntegral v 50))
        ((vectorLaw K 50).withDensity (infiniteProductDensity (fun v x => ENNReal.ofReal (localFive v hD N₀ a x)))) ≤
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite sectionJacobian 5 v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  refine product_upper _ _ (fun v => ?_) (fun v => measurable_five a hInv hD N₀ v) (fun v x => ?_)
    sectionJacobian 5 sectionJacobian_ne (by decide) a
    (fun v => push_five v _ hInv hD N₀ a hM (hg v) (hc v))
  · exact (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀) 1296 46656).measurable.comp
      (cast_open v 50).continuous.measurable
  · rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (placeWeight_range _ _ _ _ _ _).2

end Five
end SelmerRank.HigherLocalComparison
