import SelmerRank.HigherLocalBase

/-! Push the actual integral weights to the invariant base. The
density factor is bounded by the Mattuck normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherLocalComparison
open HigherRecord HigherWeilNormalized HigherLocalModels HigherWeilOrbitAtlas HigherWeilDisintegration
open HigherWeilGeometricRank HigherWeilSubmersion WeilPairAction HigherWeilLocalFactor HigherLocalIntegral
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local instance pushFinite : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem cast_density {d : ℕ}
    (f : (Fin d → LocalIntegers v) → ℝ≥0∞)
    (g : (Fin d → LocalField v) → ℝ≥0∞)
    (h : ∀ x, f x = g (castIntegral v d x)) :
    Measure.map (castIntegral v d) ((localVectorHaar v d).withDensity f) =
      ((localFieldVectorHaar v d).restrict {x | localVectorIntegral v x}).withDensity g := by
  have he : (localFieldVectorHaar v d).restrict {x | localVectorIntegral v x} =
      Measure.map (castIntegral v d) (localVectorHaar v d) := by
    rw [show {x : Fin d → LocalField v | localVectorIntegral v x} =
        Set.pi Set.univ (fun _ => (LocalIntegers v : Set (LocalField v))) by ext; simp [localVectorIntegral]; rfl]
    exact (localFieldVectorHaar_map v d).symm
  have hm := (cast_open v d).measurableEmbedding
  rw [he]
  ext B hB
  rw [Measure.map_apply hm.measurable hB,withDensity_apply _ (hB.preimage hm.measurable),
    withDensity_apply _ hB,Measure.restrict_map hm.measurable hB,hm.lintegral_map]
  exact lintegral_congr h

theorem restricted_push {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)
    (p : (Fin d → LocalField v) → Fin 2 → LocalField v) (hp : Measurable p)
    (sol : (Fin d → LocalField v) → Prop) (b : ℕ)
    (ho : IsOpen (saturated v C p sol b))
    (f : (Fin d → LocalIntegers v) → ℝ≥0∞)
    (h : ∀ x, f x = (saturated v C p sol b).indicator
      (fun y => (HigherWeilMultiplicity.M v C U y)⁻¹) (castIntegral v d x)) :
    Measure.map (p ∘ castIntegral v d) ((localVectorHaar v d).withDensity f) =
      ((weighted v C U).restrict (saturated v C p sol b)).map p := by
  rw [← Measure.map_map hp (cast_open v d).continuous.measurable,cast_density v f _ h,
    withDensity_indicator ho.measurableSet,weighted,restrict_withDensity ho.measurableSet]


theorem push_normalized {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)
    (p : (Fin d → LocalField v) → Fin 2 → LocalField v) (hp : Measurable p)
    (sol : (Fin d → LocalField v) → Prop) (b : ℕ)
    (f : (Fin d → LocalIntegers v) → ℝ≥0∞)
    (h : ∀ x, f x = (saturated v C p sol b).indicator
      (fun y => (HigherWeilMultiplicity.M v C U y)⁻¹) (castIntegral v d x))
    (r : ℕ) (hr : r ≠ 0) (J : ℚ) (hJ : J ≠ 0) (hM : MattuckInput K)
    (hc : Bound v C p (saturated v C p sol b) r (quarticLocalInvariantBase v b))
    (hpush : IsOpen (saturated v C p sol b) ∧
      Measurable (HigherWeilGluing.weight p (label v C) (orbitWeight v C) (saturated v C p sol b)) ∧
      ((weighted v C U).restrict (saturated v C p sol b)).map p =
        (ENNReal.ofReal ‖(J : LocalField v)‖ * ENNReal.ofReal (representationGoodFactor (primeNorm v) r)) •
          (localFieldVectorHaar v 2).withDensity
            (HigherWeilGluing.weight p (label v C) (orbitWeight v C) (saturated v C p sol b))) :
    ∃ g : (Fin 2 → LocalField v) → ℝ≥0∞, Measurable g ∧ (∀ z, g z ≤ 1) ∧
      (∀ z ∉ quarticLocalInvariantBase v b, g z = 0) ∧
      Measure.map (p ∘ castIntegral v d) ((localVectorHaar v d).withDensity f) =
        ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) • (localFieldVectorHaar v 2).withDensity g := by
  obtain ⟨ho,hw,he⟩ := hpush
  have hB := (quarticLocalInvariantBase_isOpen v b).measurableSet
  have hz (x) (hx : p (castIntegral v d x) ∉ quarticLocalInvariantBase v b) : f x = 0 := by
    have he : castIntegral v d x ∉ saturated v C p sol b := fun e => hx e.1
    rw [h,Set.indicator_of_notMem he]
  rw [map_withDensity_eq_restrict_of_zero_outside _ _ (hp.comp (cast_open v d).continuous.measurable)
    _ hB hz,restricted_push v C U p hp sol b ho f h,he]
  exact calibrated_density v C p (saturated v C p sol b) r J hJ hr hM _ hB hc _ hw

section Four
open QuadricWeilLocal QuadricWeilCalibration
variable (L : Type) [Field L] [CharZero L] [Algebra (LocalField v) L]

theorem push_four (a : IntegralContent K) (hM : MattuckInput K)
    (hg : ∀ x ∈ saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat,
      ∃ (g : QuadricWeilGroup.GroupFour L) (z : Fin 2 → L),
        (four L).act g (sectionFour z) = algebraMap (LocalField v) L ∘ x)
    (hc : Bound v (four (LocalField v)) invFour
      (saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat) 4
      (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    ∃ g : (Fin 2 → LocalField v) → ℝ≥0∞, Measurable g ∧ (∀ z, g z ≤ 1) ∧
      (∀ z ∉ quarticLocalInvariantBase v (contentAt a v).toNat, g z = 0) ∧
      Measure.map (invFour ∘ castIntegral v 20)
        ((localVectorHaar v 20).withDensity (fun x => ENNReal.ofReal (localFour v a x))) =
        ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 4 v) •
          (localFieldVectorHaar v 2).withDensity g := by
  refine push_normalized v (four (LocalField v)) (groupU v) invFour
    (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair 331776 191102976).measurable
    solubleFour _ _ (density_four v a) 4 (by decide) sectionJacobian sectionJacobian_ne hM hc ?_
  refine four_push v _ (saturated_invariant v _ _ _ _ invFour_act quadric_invariant)
    (fun x hx => (integral_base v _ _ hx.1).1)
    (fun x hx => change_four v x (saturated_change v _ _ _ _ invFour_act x hx))
    (through_four v _ (open_four v _) (fun x hx => ?_))
  obtain ⟨g,z,he⟩ := hg x hx
  exact rank_four x g z he

end Four
section Five
open PfaffianWeilLocal PfaffianWeilSection
variable (L : Type) [Field L] [CharZero L] [Algebra (LocalField v) L]

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
include hInv in
theorem push_five (a : IntegralContent K) (hM : MattuckInput K)
    (hg : ∀ x ∈ saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat,
      ∃ (g : PfaffianWeilGroup.GroupFive L) (z : Fin 2 → L),
        (five L).act g (sectionFive z) = algebraMap (LocalField v) L ∘ x)
    (hc : Bound v (five (LocalField v)) (invFive hD N₀)
      (saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat) 5
      (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    ∃ g : (Fin 2 → LocalField v) → ℝ≥0∞, Measurable g ∧ (∀ z, g z ≤ 1) ∧
      (∀ z ∉ quarticLocalInvariantBase v (contentAt a v).toNat, g z = 0) ∧
      Measure.map ((invFive hD N₀) ∘ castIntegral v 50)
        ((localVectorHaar v 50).withDensity (fun x => ENNReal.ofReal (localFive v hD N₀ a x))) =
        ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 5 v) •
          (localFieldVectorHaar v 2).withDensity g := by
  refine push_normalized v (five (LocalField v)) (groupU v) (invFive hD N₀)
    (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀) 1296 46656).measurable
    solubleFive _ _ (density_five v hInv hD N₀ a) 5 (by decide) sectionJacobian sectionJacobian_ne hM hc ?_
  refine five_push v hInv hD N₀ _ (saturated_invariant v _ _ _ _ (invFive_act hInv hD N₀) pfaffian_invariant)
    (fun x hx => (integral_base v _ _ hx.1).1)
    (fun x hx => change_five v hD N₀ x (saturated_change v _ _ _ _ (invFive_act hInv hD N₀) x hx))
    (through_five v hD N₀ _ (open_five v hInv hD N₀ _) (fun x hx => ?_))
  obtain ⟨g,z,he⟩ := hg x hx
  exact rank_five hInv hD N₀ x g z he

end Five

theorem pair_density (a : IntegralContent K) (g : (Fin 2 → LocalField v) → ℝ≥0∞)
    (h : ∀ z ∉ quarticLocalInvariantBase v (contentAt a v).toNat, g z = 0) :
    (localFieldVectorHaar v 2).withDensity g = (quarticCompletedLocalPairLaw v).withDensity g := by
  let B := quarticLocalInvariantBase v (contentAt a v).toNat
  have hB : MeasurableSet B := (quarticLocalInvariantBase_isOpen v _).measurableSet
  have he : B.indicator g = g := by
    funext z
    by_cases hz : z ∈ B
    · exact indicator_of_mem hz _
    · exact (indicator_of_notMem hz _).trans (h z hz).symm
  rw [←he,withDensity_indicator hB,withDensity_indicator hB,quarticCompletedLocalPairLaw_restrict a v]

end SelmerRank.HigherLocalComparison
