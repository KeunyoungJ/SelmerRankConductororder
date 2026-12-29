import SelmerRank.HigherLocalMarked
import SelmerRank.HigherProductUpper
import SelmerRank.HigherPfaffianLocalBound
import SelmerRank.HigherPencilLocal

/-! With the full orbit correspondence, the local pushforward is an
equality on the prescribed invariant base. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherLocalComparison HigherWeilNormalized HigherLocalModels WeilPairAction
open HigherWeilOrbitAtlas HigherWeilDisintegration HigherWeilMultiplicity HigherWeilGeometricRank
open HigherWeilSubmersion HigherLocalIntegral HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "Z" => Fin 2 → F
local instance markedEqualityChar : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem marked_push {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart F N G m n k d) (U : Subgroup G) (p : (Fin d → F) → Z) (hp : Measurable p)
    (sol : (Fin d → F) → Prop) (b : ℕ) (ho : IsOpen (saturated v C p sol b))
    (f : (Fin d → LocalIntegers v) → ℝ≥0∞)
    (hf : ∀ x, f x = (saturated v C p sol b).indicator
      (fun y => (M v C U y)⁻¹) (castIntegral v d x))
    (c : ℝ≥0∞)
    (hm : ∀ B : Set Z, MeasurableSet B → B ⊆ quarticLocalInvariantBase v b →
      (∫⁻ x in (saturated v C p sol b ∩ p ⁻¹' B) ∩ {x | localVectorIntegral v x},
        (M v C U x)⁻¹ ∂localFieldVectorHaar v d) = c * localFieldVectorHaar v 2 B) :
    Measure.map (p ∘ castIntegral v d) ((localVectorHaar v d).withDensity f) =
      c • (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v b) := by
  let T := quarticLocalInvariantBase v b
  have hT : MeasurableSet T := (quarticLocalInvariantBase_isOpen v b).measurableSet
  have hz (x) (hx : p (castIntegral v d x) ∉ T) : f x = 0 := by
    have hx' : castIntegral v d x ∉ saturated v C p sol b := fun e => hx e.1
    rw [hf,Set.indicator_of_notMem hx']
  rw [map_withDensity_eq_restrict_of_zero_outside _ _ (hp.comp (cast_open v d).continuous.measurable)
    _ hT hz,restricted_push v C U p hp sol b ho f hf]
  ext B hB
  rw [Measure.restrict_apply hB,Measure.map_apply hp (hB.inter hT),
    Measure.restrict_apply ((hB.inter hT).preimage hp),inter_comm,weighted,
    withDensity_apply _ (ho.measurableSet.inter ((hB.inter hT).preimage hp)),
    Measure.restrict_restrict (ho.measurableSet.inter ((hB.inter hT).preimage hp)),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hB]
  exact hm (B ∩ T) (hB.inter hT) inter_subset_right


section Four
open QuadricWeilLocal QuadricWeilCalibration

theorem marked_four_push (a : IntegralContent K) (hM : MattuckInput K) :
    Measure.map (invFour ∘ castIntegral v 20)
      ((localVectorHaar v 20).withDensity (fun x => ENNReal.ofReal (localFour v a x))) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 4 v) •
        (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v (contentAt a v).toNat) := by
  refine marked_push v (four F) (groupU v) invFour
    (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair 331776 191102976).measurable
    solubleFour _ (open_four v _) _ (density_four v a) _ ?_
  intro B hB hsub
  refine four_mass v _ (saturated_invariant v _ _ _ _ invFour_act quadric_invariant)
    (fun x hx => (integral_base v _ _ hx.1).1)
    (fun x hx => change_four v x (saturated_change v _ _ _ _ invFour_act x hx))
    (through_four v _ (open_four v _) (fun x hx => ?_)) hM B hB
    (comparison v _ _ _ _ B (fun z hz => (hsub hz).2)
      (fun z hz => marked_four_local v _ z (hsub hz)))
  obtain ⟨g,z,he⟩ := pencil_local a v x hx
  exact rank_four x g z he

end Four

section Five
open PfaffianWeilLocal PfaffianWeilSection

theorem marked_five_push (a : IntegralContent K) (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (hB : BhargavaHoPfaffianOrbit) (hM : MattuckInput K) :
    Measure.map (invFive hD N₀ ∘ castIntegral v 50)
      ((localVectorHaar v 50).withDensity (fun x => ENNReal.ofReal (localFive v hD N₀ a x))) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 5 v) •
        (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v (contentAt a v).toNat) := by
  refine marked_push v (five F) (groupU v) (invFive hD N₀)
    (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀) 1296 46656).measurable
    solubleFive _ (open_five v hInv hD N₀ _) _ (density_five v hInv hD N₀ a) _ ?_
  intro B hB' hsub
  refine five_mass v hInv hD N₀ _
    (saturated_invariant v _ _ _ _ (invFive_act hInv hD N₀) pfaffian_invariant)
    (fun x hx => (integral_base v _ _ hx.1).1)
    (fun x hx => change_five v hD N₀ x (saturated_change v _ _ _ _ (invFive_act hInv hD N₀) x hx))
    (through_five v hD N₀ _ (open_five v hInv hD N₀ _) (fun x hx => ?_)) hM B hB'
    (comparison v _ _ _ _ B (fun z hz => (hsub hz).2)
      (fun z hz => marked_five_local v hInv hD N₀ hB _ z (hsub hz)))
  obtain ⟨g,z,he⟩ := pfaffian_local a hD N₀ hB v x hx
  exact rank_five hInv hD N₀ x g z he

end Five


theorem marked_product {d : ℕ}
    (p : ∀ v : FinitePrime K, (Fin d → LocalIntegers v) → Fin 2 → LocalField v)
    (w : ∀ v : FinitePrime K, (Fin d → LocalIntegers v) → ℝ≥0∞)
    (hp : ∀ v, Measurable (p v)) (hw : ∀ v, Measurable (w v))
    (hw' : ∀ v x, w v x ≤ 1) (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0)
    (a : IntegralContent K)
    (h : ∀ v, Measure.map (p v) ((localVectorHaar v d).withDensity (w v)) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) •
        (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    Measure.map (pairMap p) ((vectorLaw K d).withDensity (infiniteProductDensity w)) =
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  let := finitePrime_countable (K:=K)
  let B (v : FinitePrime K) := quarticLocalInvariantBase v (contentAt a v).toNat
  have hB (v) : MeasurableSet (B v) := (quarticLocalInvariantBase_isOpen v _).measurableSet
  let g (v : FinitePrime K) : (Fin 2 → LocalField v) → ℝ≥0∞ := (B v).indicator 1
  have hg (v) : Measurable (g v) := measurable_const.indicator (hB v)
  have hg' (v z) : g v z ≤ 1 := by
    unfold g
    by_cases hz : z ∈ B v <;> simp [hz]
  have he (v) : Measure.map (p v) ((localVectorHaar v d).withDensity (w v)) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) • (quarticCompletedLocalPairLaw v).withDensity (g v) := by
    rw [h,show g v = (B v).indicator 1 from rfl,withDensity_indicator (hB v),withDensity_one,
      quarticCompletedLocalPairLaw_restrict a v]
  rw [product_push p w hp hw hw' J r hJ hr g hg hg' he]
  have h₁ : infiniteProductDensity g = (Set.univ.pi B).indicator 1 := by
    funext x
    rw [show infiniteProductDensity g x = _ from
      (infiniteProductDensity_indicator (fun _ => 1) B x).symm]
    congr 1
    funext y
    exact le_antisymm (infiniteProductDensity_le_one _ _) (le_iInf fun s => by simp)
  rw [h₁,withDensity_indicator (MeasurableSet.univ_pi hB),withDensity_one]
  rfl


theorem marked_four_product (a : IntegralContent K) (hM : MattuckInput K) :
    Measure.map (pairMap (fun v => invFour ∘ castIntegral v 20))
        ((vectorLaw K 20).withDensity (infiniteProductDensity (fun v x => ENNReal.ofReal (localFour v a x)))) =
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite QuadricWeilCalibration.sectionJacobian 4 v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  refine marked_product _ _ (fun v => ?_) (measurable_four a) (fun v x => ?_)
    _ 4 QuadricWeilCalibration.sectionJacobian_ne (by decide) a (fun v => marked_four_push v a hM)
  · exact (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair 331776 191102976).measurable.comp
      (cast_open v 20).continuous.measurable
  · rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (placeWeight_range _ _ _ _ _ _).2

theorem marked_five_product (a : IntegralContent K) (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (hB : BhargavaHoPfaffianOrbit) (hM : MattuckInput K) :
    Measure.map (pairMap (fun v => (invFive hD N₀) ∘ castIntegral v 50))
        ((vectorLaw K 50).withDensity (infiniteProductDensity (fun v x => ENNReal.ofReal (localFive v hD N₀ a x)))) =
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite PfaffianWeilSection.sectionJacobian 5 v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  refine marked_product _ _ (fun v => ?_) (measurable_five a hInv hD N₀) (fun v x => ?_)
    _ 5 PfaffianWeilSection.sectionJacobian_ne (by decide) a (fun v => marked_five_push v a hInv hD N₀ hB hM)
  · exact (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀) 1296 46656).measurable.comp
      (cast_open v 50).continuous.measurable
  · rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (placeWeight_range _ _ _ _ _ _).2

end SelmerRank.HigherRecord
