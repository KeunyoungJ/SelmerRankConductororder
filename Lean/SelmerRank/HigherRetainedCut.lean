import SelmerRank.HigherCellCut
import SelmerRank.HigherCutTest

/-! The conductor and fixed-cell tests take value one on every
retained point in its integral beta orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherWeilNormalized HigherSiegel WeilPairAdmissible QuarticPoint
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (a : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))
    (b X Z : ℝ) (c : ℕ)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c) (hExc : wildPlaces K ⊆ S)
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hcell : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c) (hT : i.1.1 ⊆ S)
    (hX : 0 < X)

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
include hc hExc in
theorem unit_test_four (j : Retained hC 4 (fun _ _ => 1) a S b X Z)
    (y : Fin 20 → K) (hp : invFour y 0 = j.1.val.val.1 ∧ invFour y 1 = j.1.val.val.2)
    (q : Class K) (h : integralFour q y) :
    let x := integralModel (beta q • model y) h
    archTest quadricDeltaStarData S c (cut c invFour
      (conductorTest quadricDeltaStarInvariantPair 24 (chosenContent a) hC c X))
      y x (quadricDeltaStarData.activePrimes S x) = 1 := by
  intro x
  apply cut_exact _ _ _ _ _ _ j.1.val hp
  rw [conductor_four _ hC hS hP c hc S hExc X j.1.val
    (retained_data hC 4 _ a S b X Z j).2.2 y hp q h]
  exact ite_eq_left (retained_sample hC a X Z 4 _ S b j).2.1

include hcell hT hX in
theorem cell_test_four (j : Retained hC 4 (fun X E => ind (actualCellInside R H Γ i X E)) a S b X Z)
    (y : Fin 20 → K) (hp : invFour y 0 = j.1.val.val.1 ∧ invFour y 1 = j.1.val.val.2)
    (q : Class K) (h : integralFour q y) :
    let x := integralModel (beta q • model y) h
    archTest quadricDeltaStarData S c (cut c invFour
      (cellTest quadricDeltaStarInvariantPair 24 R H Γ i (chosenContent a) c X))
      y x (quadricDeltaStarData.activePrimes S x) = 1 := by
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := retained_data hC 4 _ a S b X Z j
  apply cut_exact _ _ _ _ _ _ j.1.val hp
  rw [cell_four R H Γ i hR _ c hcell S hT X hX j.1.val (pair_regular _ h₁ h₂) h₃ y hp q h]
  exact (retained_sample hC a X Z 4 _ S b j).2.2

end Four
section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
include hc hExc in
theorem unit_test_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (j : Retained hC 5 (fun _ _ => 1) a S b X Z)
    (y : Fin 50 → K) (hp : invFive hD N₀ y 0 = j.1.val.val.1 ∧ invFive hD N₀ y 1 = j.1.val.val.2)
    (q : Class K) (h : integralFive q y) :
    let x := integralModel (beta q • model y) h
    archTest (pfaffianScaledDiscriminantData hD) S c (cut c (invFive hD N₀)
      (conductorTest (pfaffianActualInvariantPair hD N₀) 6 (chosenContent a) hC c X))
      y x ((pfaffianScaledDiscriminantData hD).activePrimes S x) = 1 := by
  intro x
  apply cut_exact _ _ _ _ _ _ j.1.val hp
  rw [conductor_five _ hC hS hP c hc S hExc hInv hD N₀ X j.1.val
    (retained_data hC 5 _ a S b X Z j).2.2 y hp q h]
  exact ite_eq_left (retained_sample hC a X Z 5 _ S b j).2.1

include hcell hT hX in
theorem cell_test_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (j : Retained hC 5 (fun X E => ind (actualCellInside R H Γ i X E)) a S b X Z)
    (y : Fin 50 → K) (hp : invFive hD N₀ y 0 = j.1.val.val.1 ∧ invFive hD N₀ y 1 = j.1.val.val.2)
    (q : Class K) (h : integralFive q y) :
    let x := integralModel (beta q • model y) h
    archTest (pfaffianScaledDiscriminantData hD) S c (cut c (invFive hD N₀)
      (cellTest (pfaffianActualInvariantPair hD N₀) 6 R H Γ i (chosenContent a) c X))
      y x ((pfaffianScaledDiscriminantData hD).activePrimes S x) = 1 := by
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := retained_data hC 5 _ a S b X Z j
  apply cut_exact _ _ _ _ _ _ j.1.val hp
  rw [cell_five R H Γ i hR _ c hcell S hT hInv hD N₀ X hX j.1.val (pair_regular _ h₁ h₂) h₃ y hp q h]
  exact (retained_sample hC a X Z 5 _ S b j).2.2

end Five

end SelmerRank.HigherRecord
