import SelmerRank.HigherArchArea
import SelmerRank.HigherWeilInvariantJet
import SelmerRank.HigherWeilLocalCharts
import SelmerRank.HigherWeilNormalized
import SelmerRank.PfaffianWeilCalibration
import SelmerRank.HigherWeilLocalSections

/-! The Jacobians in the archimedean identity charts are the
same rational constants as in the local invariant pushforward. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Filter Topology Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
open HigherWeilDerivative HigherWeilNormalized HigherWeilInvariantJet
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

theorem calibrated_four (σ : (Fin 2 → F) → Fin 20 → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin 20 → F)) (hL : HasStrictFDerivAt σ L z)
    (hσ : ∀ᶠ y in 𝓝 z, invFour (σ y) = y) :
    ∃ M : (Axis 18 → F) →L[F] (Axis 18 → F),
      HasStrictFDerivAt (HigherWeilLocalCharts.four.chart σ) M (base 18 z) ∧
      M.det = (QuadricWeilCalibration.sectionJacobian:F) := by
  have h := rightInverse quadricDeltaStarInvariantPair (331776:F) 191102976 σ z L hL.hasFDerivAt hσ
  exact HigherWeilLocalCharts.four.calibrated σ z L hL L.toLinearMap.toMatrix'
    (fun u => (LinearMap.toMatrix'_mulVec _ u).symm) (QuadricWeilCalibration.jac_of_rightInverse _ _ h)

theorem calibrated_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (σ : (Fin 2 → F) → Fin 50 → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin 50 → F)) (hL : HasStrictFDerivAt σ L z)
    (hσ : ∀ᶠ y in 𝓝 z, invFive hD N₀ (σ y) = y) :
    ∃ M : (Axis 48 → F) →L[F] (Axis 48 → F),
      HasStrictFDerivAt (HigherWeilLocalCharts.five.chart σ) M (base 48 z) ∧
      M.det = (PfaffianWeilSection.sectionJacobian:F) := by
  have h := rightInverse (pfaffianActualInvariantPair hD N₀) (1296:F) 46656 σ z L hL.hasFDerivAt hσ
  have hc := PfaffianWeilCalibration.jac_of_rightInverse hD N₀ hInv _ _ h
  rw [PfaffianWeilCalibration.sectionJacobian_identical] at hc
  exact HigherWeilLocalCharts.five.calibrated σ z L hL L.toLinearMap.toMatrix'
    (fun u => (LinearMap.toMatrix'_mulVec _ u).symm) hc


theorem section_chart_four (z : Fin 2 → F) :
    ∃ M : (Axis 18 → F) →L[F] (Axis 18 → F),
      HasStrictFDerivAt (HigherWeilLocalCharts.four.chart sectionFour) M (base 18 z) ∧
      M.det = (QuadricWeilCalibration.sectionJacobian:F) := by
  obtain ⟨L,hL,hU⟩ := HigherWeilLocalSections.strict (@SectionKernel.quadricSection)
    (@quadricSection_map) quadricSectionDirections quadricSection_dual z
  exact HigherWeilLocalCharts.four.calibrated sectionFour z L hL _ hU
    (QuadricWeilCalibration.jac_of_rightInverse _ _ (QuadricWeilCalibration.section_rightInverse (z 0) (z 1)))

theorem section_chart_five (z : Fin 2 → F) :
    ∃ M : (Axis 48 → F) →L[F] (Axis 48 → F),
      HasStrictFDerivAt (HigherWeilLocalCharts.five.chart sectionFive) M (base 48 z) ∧
      M.det = (PfaffianWeilSection.sectionJacobian:F) := by
  obtain ⟨L,hL,hU⟩ := HigherWeilLocalSections.strict (@SectionKernel.pfaffianSection)
    (@pfaffianSection_map) pfaffianSectionDirections pfaffianSection_dual z
  exact HigherWeilLocalCharts.five.calibrated sectionFive z L hL _ hU
    (PfaffianWeilSection.calibrated (z 0) (z 1))

end SelmerRank.HigherSiegel
