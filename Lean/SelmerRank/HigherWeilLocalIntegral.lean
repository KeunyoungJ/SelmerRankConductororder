import SelmerRank.HigherWeilIntegralWeight
import SelmerRank.HigherWeilInvariantJet
import SelmerRank.HigherWeilNormalized
import SelmerRank.PfaffianWeilCalibration
import SelmerRank.HigherWeilCorrection

/-! The local weighted integral on normalized orbits for levels four
and five. The integral on the explicit Weierstrass sections needs no
minimization hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Matrix
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilLocalIntegral
open HigherWeilNormalized HigherWeilMultiplicity HigherWeilIntegralWeight
open HigherWeilOrbitVolume HigherWeilRepresentation HigherWeilArrivalMeasure
open HigherWeilPatchVolume WeilPairAction HigherSiegel HigherWeilCorrection

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

def StrictSection {d : ℕ} (p : (Fin d → F) → Fin 2 → F)
    (σ : (Fin 2 → F) → Fin d → F) (z : Fin 2 → F) : Prop :=
  (∀ᶠ y in 𝓝 z, p (σ y) = y) ∧ ∃ L : (Fin 2 → F) →L[F] (Fin d → F), HasStrictFDerivAt σ L z

theorem StrictSection.at_point {d : ℕ} {p : (Fin d → F) → Fin 2 → F}
    {σ : (Fin 2 → F) → Fin d → F} {z : Fin 2 → F} (h : StrictSection v p σ z) :
    p (σ z) = z := h.1.self_of_nhds

section Four
open QuadricWeilLocal QuadricLocalHaar QuadricWeilCalibration

theorem four_integral (σ : (Fin 2 → F) → Fin 20 → F) (T : Set (Fin 2 → F))
    (hT : MeasurableSet T) (hr : ∀ z ∈ T, regular z) (hσ : ∀ z ∈ T, invFour (σ z) = z)
    (h : ∀ z ∈ T, ∀ g, Around v (groupHaar v) (HigherWeilPatchVolume.orbit (four F).act σ)
      (sectionJacobian : F) g z)
    (hp : ∀ z ∈ T, ∃ g, localVectorIntegral v ((four F).act g (σ z))) :
    MeasurableSet (region v (four F) σ T) ∧ Measurable (M v (four F) (groupU v)) ∧
    (∫⁻ y in region v (four F) σ T, (M v (four F) (groupU v) y)⁻¹ ∂localFieldVectorHaar v 20) =
      ENNReal.ofReal ‖(sectionJacobian : F)‖ * (ENNReal.ofReal (groupVolume v) *
        ∫⁻ z in T, (stab v (four F) (σ z) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  refine HigherWeilIntegralWeight.integral v (four F) (groupU v) (groupU_compact v)
    (groupHaar v) (ENNReal.ofReal (groupVolume v)) (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
    ENNReal.ofReal_ne_top four_matrix four_act (four_mass v) σ T hT ?_ _ h ?_ hp
  · apply separate_of_recover invFour
    intro p hp
    change invFour ((four F).act p.1⁻¹ (σ p.2)) = _
    rw [invFour_act,hσ p.2 hp]
  · intro z hz
    exact four_finite v (σ z) (by rw [hσ z hz]; exact hr z hz)

theorem four_canonical (T : Set (Fin 2 → F)) (hT : MeasurableSet T)
    (hr : ∀ z ∈ T, regular z) (ht : ∀ z ∈ T, localVectorIntegral v z) :
    MeasurableSet (region v (four F) sectionFour T) ∧ Measurable (M v (four F) (groupU v)) ∧
    (∫⁻ y in region v (four F) sectionFour T, (M v (four F) (groupU v) y)⁻¹ ∂localFieldVectorHaar v 20) =
      ENNReal.ofReal ‖(sectionJacobian : F)‖ * (ENNReal.ofReal (groupVolume v) *
        ∫⁻ z in T, (stab v (four F) (sectionFour z) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  apply four_integral v _ T hT hr (fun z _ => invFour_section z)
    (fun z _ g => HigherWeilLocalSections.four_section v g z)
  intro z hz
  exact ⟨1,by rw [Chart.act_one]; exact sectionFour_integral v z (ht z hz)⟩

theorem four_around (σ : (Fin 2 → F) → Fin 20 → F) (z : Fin 2 → F)
    (h : StrictSection v invFour σ z) (g : QuadricWeilGroup.GroupFour F) :
    Around v (groupHaar v) (HigherWeilPatchVolume.orbit (four F).act σ)
      (sectionJacobian : F) g z := by
  obtain ⟨hσ,L,hL⟩ := h
  exact HigherWeilLocalCharts.four_chart v g σ z L hL L.toLinearMap.toMatrix'
    (fun u => (LinearMap.toMatrix'_mulVec _ u).symm)
    (HigherWeilInvariantJet.rightInverse quadricDeltaStarInvariantPair 331776 191102976
      σ z L hL.hasFDerivAt hσ)

theorem four_change (σ : (Fin 2 → F) → Fin 20 → F) (T : Set (Fin 2 → F))
    (hT : MeasurableSet T) (hr : ∀ z ∈ T, regular z)
    (hσ : ∀ z ∈ T, StrictSection v invFour σ z)
    (hp : ∀ z ∈ T, IntegralChange v (four F) quadricDiscriminant (σ z)) :
    MeasurableSet (region v (four F) σ T) ∧ Measurable (M v (four F) (groupU v)) ∧
    (∫⁻ y in region v (four F) σ T, (M v (four F) (groupU v) y)⁻¹ ∂localFieldVectorHaar v 20) =
      ENNReal.ofReal ‖(sectionJacobian : F)‖ * (ENNReal.ofReal (groupVolume v) *
        ∫⁻ z in T, (stab v (four F) (σ z) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  apply four_integral v _ T hT hr (fun z hz => (hσ z hz).at_point v)
    (fun z hz => four_around v σ z (hσ z hz))
  intro z hz
  exact arrival_four v _ (discr_four _ (by rw [(hσ z hz).at_point v]; exact hr z hz)) (hp z hz)

end Four

section Five
open PfaffianWeilLocal PfaffianLocalHaar PfaffianWeilSection

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

include hInv in
theorem five_integral (σ : (Fin 2 → F) → Fin 50 → F) (T : Set (Fin 2 → F))
    (hT : MeasurableSet T) (hr : ∀ z ∈ T, regular z) (hσ : ∀ z ∈ T, invFive hD N₀ (σ z) = z)
    (h : ∀ z ∈ T, ∀ g, Around v (groupHaar v) (HigherWeilPatchVolume.orbit (five F).act σ)
      (sectionJacobian : F) g z)
    (hp : ∀ z ∈ T, ∃ g, localVectorIntegral v ((five F).act g (σ z))) :
    MeasurableSet (region v (five F) σ T) ∧ Measurable (M v (five F) (groupU v)) ∧
    (∫⁻ y in region v (five F) σ T, (M v (five F) (groupU v) y)⁻¹ ∂localFieldVectorHaar v 50) =
      ENNReal.ofReal ‖(sectionJacobian : F)‖ * (ENNReal.ofReal (groupVolume v) *
        ∫⁻ z in T, (stab v (five F) (σ z) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  refine HigherWeilIntegralWeight.integral v (five F) (groupU v) (groupU_compact v)
    (groupHaar v) (ENNReal.ofReal (groupVolume v)) (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
    ENNReal.ofReal_ne_top five_matrix five_act (five_mass v) σ T hT ?_ _ h ?_ hp
  · apply separate_of_recover (invFive hD N₀)
    intro p hp
    change invFive hD N₀ ((five F).act p.1⁻¹ (σ p.2)) = _
    rw [invFive_act hInv,hσ p.2 hp]
  · intro z hz
    exact five_finite v hInv hD N₀ (σ z) (by rw [hσ z hz]; exact hr z hz)

include hInv hD N₀ in
theorem five_canonical (T : Set (Fin 2 → F)) (hT : MeasurableSet T)
    (hr : ∀ z ∈ T, regular z) (ht : ∀ z ∈ T, localVectorIntegral v z) :
    MeasurableSet (region v (five F) sectionFive T) ∧ Measurable (M v (five F) (groupU v)) ∧
    (∫⁻ y in region v (five F) sectionFive T, (M v (five F) (groupU v) y)⁻¹ ∂localFieldVectorHaar v 50) =
      ENNReal.ofReal ‖(sectionJacobian : F)‖ * (ENNReal.ofReal (groupVolume v) *
        ∫⁻ z in T, (stab v (five F) (sectionFive z) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  apply five_integral v hInv hD N₀ _ T hT hr (fun z _ => invFive_section hD N₀ z)
    (fun z _ g => HigherWeilLocalSections.five_section v g z)
  intro z hz
  exact ⟨1,by rw [Chart.act_one]; exact sectionFive_integral v z (ht z hz)⟩

include hInv in
theorem five_around (σ : (Fin 2 → F) → Fin 50 → F) (z : Fin 2 → F)
    (h : StrictSection v (invFive hD N₀) σ z) (g : PfaffianWeilGroup.GroupFive F) :
    Around v (groupHaar v) (HigherWeilPatchVolume.orbit (five F).act σ)
      (sectionJacobian : F) g z := by
  obtain ⟨hσ,L,hL⟩ := h
  rw [←PfaffianWeilCalibration.sectionJacobian_identical]
  exact PfaffianWeilCalibration.five_chart hD N₀ hInv v g σ z L hL L.toLinearMap.toMatrix'
    (fun u => (LinearMap.toMatrix'_mulVec _ u).symm)
    (HigherWeilInvariantJet.rightInverse (pfaffianActualInvariantPair hD N₀) 1296 46656
      σ z L hL.hasFDerivAt hσ)

include hInv in
theorem five_change (σ : (Fin 2 → F) → Fin 50 → F) (T : Set (Fin 2 → F))
    (hT : MeasurableSet T) (hr : ∀ z ∈ T, regular z)
    (hσ : ∀ z ∈ T, StrictSection v (invFive hD N₀) σ z)
    (hp : ∀ z ∈ T, IntegralChange v (five F) pfaffianDiscriminant (σ z)) :
    MeasurableSet (region v (five F) σ T) ∧ Measurable (M v (five F) (groupU v)) ∧
    (∫⁻ y in region v (five F) σ T, (M v (five F) (groupU v) y)⁻¹ ∂localFieldVectorHaar v 50) =
      ENNReal.ofReal ‖(sectionJacobian : F)‖ * (ENNReal.ofReal (groupVolume v) *
        ∫⁻ z in T, (stab v (five F) (σ z) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  apply five_integral v hInv hD N₀ _ T hT hr (fun z hz => (hσ z hz).at_point v)
    (fun z hz => five_around v hInv hD N₀ σ z (hσ z hz))
  intro z hz
  exact arrival_five v hInv _ (discr_five hD N₀ _ (by rw [(hσ z hz).at_point v]; exact hr z hz)) (hp z hz)

end Five
end SelmerRank.HigherWeilLocalIntegral
