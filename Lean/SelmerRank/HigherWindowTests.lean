import SelmerRank.HigherUniformWindow
import SelmerRank.HigherRetainedCut

/-! The orbit tests in the beta estimate can be imposed on the
archimedean regions once the retained label has been fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (a : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))
    (b X Z : ℝ) (c : ℕ)

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

def SelectedFour (f : Labels K 20 c → (Fin 20 → K) → ℝ) :=
  ∀ j : Retained hC 4 U a S b X Z,
    ∀ y : Fin 20 → K, invFour y 0 = j.1.val.val.1 ∧ invFour y 1 = j.1.val.val.2 →
    ∀ q : Class K, ∀ h : integralFour q y,
      let x := integralModel (beta q • model y) h
      archTest quadricDeltaStarData S c f y x (quadricDeltaStarData.activePrimes S x) = 1

end Four

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
variable (f : Labels K 20 c → (Fin 20 → K) → ℝ)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c) (hExc : wildPlaces K ⊆ S)
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hcell : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c) (hT : i.1.1 ⊆ S)
    (hX : 0 < X)

include hc hExc in
theorem selected_unit_four :
    SelectedFour hC (fun _ _ => 1) a S b X Z c (cut c invFour
      (conductorTest quadricDeltaStarInvariantPair 24 (chosenContent a) hC c X)) :=
  fun j y hy q h => unit_test_four hC a S b X Z c hS hP hc hExc j y hy q h

include hcell hT hX in
theorem selected_cell_four :
    SelectedFour hC (fun X E => ind (actualCellInside R H Γ i X E)) a S b X Z c
      (cut c invFour (cellTest quadricDeltaStarInvariantPair 24 R H Γ i (chosenContent a) c X)) :=
  fun j y hy q h => cell_test_four hC a S b X Z c R H Γ i hR hcell hT hX j y hy q h

theorem selected_translate_four (hf : SelectedFour hC U a S b X Z c f)
    (j : Retained hC 4 U a S b X Z) (x : Fin 20 → K)
    (hx : invFour x 0 = j.1.val.val.1 ∧ invFour x 1 = j.1.val.val.2)
    (q : Class K) (y : Fin 20 → K) (hy : y ∈ MulAction.orbit (GroupFour K) x)
    (z : AdelicVectors K 20) (hz : ∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) :
    f (labels quadricDeltaStarData c z (S ∪ quadricDeltaStarData.activePrimes S z)) y = 1 := by
  have he : integralFour q y := fun v i => by
    change localValuation v ((beta q v • model y v) i) ≤ 1
    rw [←hz v]
    exact (z v i).property
  have hp : invFour y = invFour x := by
    obtain ⟨g,rfl⟩ := hy
    exact invFour_act g x
  have h : integralModel (beta q • model y) he = z :=
    funext fun v => funext fun i => Subtype.ext (congrFun (hz v).symm i)
  have ht := hf j y (hp ▸ hx) q he
  dsimp only at ht
  rw [h] at ht
  exact ht

end Four
section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

def SelectedFive (f : Labels K 50 c → (Fin 50 → K) → ℝ) :=
  ∀ j : Retained hC 5 U a S b X Z,
    ∀ y : Fin 50 → K, invFive hD N₀ y 0 = j.1.val.val.1 ∧ invFive hD N₀ y 1 = j.1.val.val.2 →
    ∀ q : Class K, ∀ h : integralFive q y,
      let x := integralModel (beta q • model y) h
      archTest (pfaffianScaledDiscriminantData hD) S c f y x ((pfaffianScaledDiscriminantData hD).activePrimes S x) = 1

end Five

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (f : Labels K 50 c → (Fin 50 → K) → ℝ)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c) (hExc : wildPlaces K ⊆ S)
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hcell : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c) (hT : i.1.1 ⊆ S)
    (hX : 0 < X)

include hInv hc hExc in
theorem selected_unit_five :
    SelectedFive hC (fun _ _ => 1) a S b X Z c hD N₀ (cut c (invFive hD N₀)
      (conductorTest (pfaffianActualInvariantPair hD N₀) 6 (chosenContent a) hC c X)) :=
  fun j y hy q h => unit_test_five hC a S b X Z c hS hP hc hExc hInv hD N₀ j y hy q h

include hInv hcell hT hX in
theorem selected_cell_five :
    SelectedFive hC (fun X E => ind (actualCellInside R H Γ i X E)) a S b X Z c hD N₀
      (cut c (invFive hD N₀) (cellTest (pfaffianActualInvariantPair hD N₀) 6 R H Γ i (chosenContent a) c X)) :=
  fun j y hy q h => cell_test_five hC a S b X Z c R H Γ i hR hcell hT hX hInv hD N₀ j y hy q h

include hInv in
theorem selected_translate_five (hf : SelectedFive hC U a S b X Z c hD N₀ f)
    (j : Retained hC 5 U a S b X Z) (x : Fin 50 → K)
    (hx : invFive hD N₀ x 0 = j.1.val.val.1 ∧ invFive hD N₀ x 1 = j.1.val.val.2)
    (q : Class K) (y : Fin 50 → K) (hy : y ∈ MulAction.orbit (GroupFive K) x)
    (z : AdelicVectors K 50) (hz : ∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) :
    f (labels (pfaffianScaledDiscriminantData hD) c z (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S z)) y = 1 := by
  have he : integralFive q y := fun v i => by
    change localValuation v ((beta q v • model y v) i) ≤ 1
    rw [←hz v]
    exact (z v i).property
  have hp : invFive hD N₀ y = invFive hD N₀ x := by
    obtain ⟨g,rfl⟩ := hy
    exact invFive_act hInv hD N₀ g x
  have h : integralModel (beta q • model y) he = z :=
    funext fun v => funext fun i => Subtype.ext (congrFun (hz v).symm i)
  have ht := hf j y (hp ▸ hx) q he
  dsimp only at ht
  rw [h] at ht
  exact ht

end Five
end SelmerRank.HigherRecord
