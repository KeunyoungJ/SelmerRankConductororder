import SelmerRank.HigherConductorLabel
import SelmerRank.HigherPointwiseRecord

/-! The joint finite label and the archimedean invariant pair
recover the actual strict conductor test. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherWeilNormalized HigherSiegel WeilPairAdmissible QuarticPoint
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hb : b ≠ 0)
    (a : IntegralContent K) (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v

include hb in
theorem conductorPair_rational (p : Pair K) (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (x : Fin (n+1) → O)
    (hA : I.evalA ((LocalIntegers v).subtype ∘ x) / (b:F)^4 = algebraMap K F p.val.1)
    (hB : I.evalB ((LocalIntegers v).subtype ∘ x) / (b:F)^6 = algebraMap K F p.val.2) :
    conductorPair I b a v x (quarticExactContentLocalPair a p ha v) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let r := quarticExactContentLocalPair a p ha v
  let z := localUniformizerPow v (contentAt a v).toNat
  have hz : z ≠ 0 := localUniformizerPow_nonzero v _
  have he := congrFun (quarticNormalizeFinitePair_rational a p ha) v
  change quarticPairDilation v z⁻¹ (quarticPairCompletion p v) = quarticIntegralPairCast v r at he
  rw [quarticPairDilation_apply] at he
  have hr₁ : z⁻¹ ^ 4 * algebraMap K F p.val.1 = (r.1:F) := congrFun he 0
  have hr₂ : z⁻¹ ^ 6 * algebraMap K F p.val.2 = (r.2:F) := congrFun he 1
  have hbn : (b:F) ≠ 0 := Nat.cast_ne_zero.mpr hb
  constructor
  · change (LocalIntegers v).subtype (I.evalA x) = ((b:F)*z)^4 * (r.1:F)
    rw [I.evalA_map,←hr₁,←hA]
    field_simp
    rfl
  · change (LocalIntegers v).subtype (I.evalB x) = ((b:F)*z)^6 * (r.2:F)
    rw [I.evalB_map,←hr₂,←hB]
    field_simp
    rfl

variable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (c : ℕ)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c)
    (S : Finset (FinitePrime K)) (hExc : wildPlaces K ⊆ S)

def conductorTest (X : ℝ) (l : Labels K (n+1) c) (p : ArchPair K) : ℝ :=
  if ∃ w, quarticConductorCutGraph ((conductorParameter I b a hC c X l,p),w) then 1 else 0

include hb hc hExc in
theorem conductorTest_exact (X : ℝ) (p : Pair K) (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x)
    (he : ∀ v, conductorPair I b a v (x v) (quarticExactContentLocalPair a p ha v)) :
    conductorTest I b a hC c X (labels D c x (S ∪ D.activePrimes S x)) (archPairOf p) =
      if ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X then 1 else 0 := by
  obtain ⟨i,hi,hq⟩ := quarticExactContentLocalPair_index hC a p ha
  rw [conductorTest,conductorParameter_index I b hb a hC hS hP c hc X S hExc x hx _ i he hi,
    quarticConductorCutGraph_pair_iff hC a p ha i hq X]


local instance cutChar (w : FinitePrime K) : CharZero (LocalField w) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
include hc hExc in
theorem conductor_four (X : ℝ) (p : Pair K) (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (y : Fin 20 → K) (hp : invFour y 0 = p.val.1 ∧ invFour y 1 = p.val.2)
    (q : Class K) (h : integralFour q y) :
    let x := integralModel (beta q • model y) h
    conductorTest quadricDeltaStarInvariantPair 24 a hC c X
      (labels quadricDeltaStarData c x (S ∪ quadricDeltaStarData.activePrimes S x)) (archPairOf p) =
      if ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X then 1 else 0 := by
  intro x
  have hd (v : FinitePrime K) := record_four p y hp v (beta q v) (x v) rfl
  obtain ⟨hn,hf,_⟩ := local_order quadricDeltaStarData x _
    (mul_ne_zero (by norm_num : (24^12:K) ≠ 0) (shortCurve p).Δ'.ne_zero) hd
  apply conductorTest_exact _ _ (by decide) a hC hS hP c hc S hExc X p ha x ⟨hn,hf⟩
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
include hc hExc in
theorem conductor_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (X : ℝ) (p : Pair K) (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (y : Fin 50 → K) (hp : invFive hD N₀ y 0 = p.val.1 ∧ invFive hD N₀ y 1 = p.val.2)
    (q : Class K) (h : integralFive q y) :
    let x := integralModel (beta q • model y) h
    conductorTest (pfaffianActualInvariantPair hD N₀) 6 a hC c X
      (labels (pfaffianScaledDiscriminantData hD) c x (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S x)) (archPairOf p) =
      if ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X then 1 else 0 := by
  intro x
  have hd (v : FinitePrime K) := record_five hInv hD N₀ p y hp v (beta q v) (x v) rfl
  obtain ⟨hn,hf,_⟩ := local_order (pfaffianScaledDiscriminantData hD) x _
    (mul_ne_zero (by norm_num : (6^12:K) ≠ 0) (shortCurve p).Δ'.ne_zero) hd
  apply conductorTest_exact _ _ (by decide) a hC hS hP c hc S hExc X p ha x ⟨hn,hf⟩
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
