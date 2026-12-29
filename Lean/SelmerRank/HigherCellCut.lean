import SelmerRank.HigherCellLabel

/-! The actual cell cut at a rational point of either beta lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherWeilNormalized HigherSiegel WeilPairAdmissible QuarticPoint
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (a : IntegralContent K) (c : ℕ)
    (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c)
    (S : Finset (FinitePrime K)) (hS : i.1.1 ⊆ S)
local instance cellChar (w : FinitePrime K) : CharZero (LocalField w) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
include hc hS in
theorem cell_four (X : ℝ) (hX : 0 < X) (p : Pair K) (hr : regularClass (pairClass p) = true) (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (y : Fin 20 → K) (hp : invFour y 0 = p.val.1 ∧ invFour y 1 = p.val.2)
    (q : Class K) (h : integralFour q y) :
    let x := integralModel (beta q • model y) h
    cellTest quadricDeltaStarInvariantPair 24 R H Γ i a c X
      (labels quadricDeltaStarData c x (S ∪ quadricDeltaStarData.activePrimes S x)) (archPairOf p) =
      ind (actualCellInside R H Γ i X (pairClass p)) := by
  intro x
  have hd (v : FinitePrime K) := record_four p y hp v (beta q v) (x v) rfl
  obtain ⟨hn,hf,_⟩ := local_order quadricDeltaStarData x _
    (mul_ne_zero (by norm_num : (24^12:K) ≠ 0) (shortCurve p).Δ'.ne_zero) hd
  apply cellTest_exact _ _ (by decide) R H Γ i hR a c hc S hS X hX p ha hr x ⟨hn,hf⟩
  intro v
  have hi := invFour_act (beta q v) (model y v)
  change invFour ((LocalIntegers v).subtype ∘ x v) = _ at hi
  apply conductorPair_rational _ _ (by decide) a v p ha
  · norm_num
    rw [←hp.1]
    refine (congrFun hi 0).trans ?_
    simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
  · norm_num
    rw [←hp.2]
    refine (congrFun hi 1).trans ?_
    simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
include hc hS in
theorem cell_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (X : ℝ) (hX : 0 < X) (p : Pair K) (hr : regularClass (pairClass p) = true) (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (y : Fin 50 → K) (hp : invFive hD N₀ y 0 = p.val.1 ∧ invFive hD N₀ y 1 = p.val.2)
    (q : Class K) (h : integralFive q y) :
    let x := integralModel (beta q • model y) h
    cellTest (pfaffianActualInvariantPair hD N₀) 6 R H Γ i a c X
      (labels (pfaffianScaledDiscriminantData hD) c x (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S x)) (archPairOf p) =
      ind (actualCellInside R H Γ i X (pairClass p)) := by
  intro x
  have hd (v : FinitePrime K) := record_five hInv hD N₀ p y hp v (beta q v) (x v) rfl
  obtain ⟨hn,hf,_⟩ := local_order (pfaffianScaledDiscriminantData hD) x _
    (mul_ne_zero (by norm_num : (6^12:K) ≠ 0) (shortCurve p).Δ'.ne_zero) hd
  apply cellTest_exact _ _ (by decide) R H Γ i hR a c hc S hS X hX p ha hr x ⟨hn,hf⟩
  intro v
  have hi := invFive_act hInv hD N₀ (beta q v) (model y v)
  change invFive hD N₀ ((LocalIntegers v).subtype ∘ x v) = _ at hi
  apply conductorPair_rational _ _ (by decide) a v p ha
  · norm_num
    rw [←hp.1]
    refine (congrFun hi 0).trans ?_
    simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
  · norm_num
    rw [←hp.2]
    refine (congrFun hi 1).trans ?_
    simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]

end Five
end SelmerRank.HigherRecord
