import SelmerRank.CubicRecordDiscrepancy
import SelmerRank.CubicBodyExpansion

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option Elab.async false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal Topology

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

local instance bodyVectorProbability : IsProbabilityMeasure (vectorLaw K 10) := by
  unfold vectorLaw
  infer_instance

section
variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
    (w : CubicBodyLabels K c→ℝ)

def bodyRecordSet (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) :
    Set (AdelicVectors K 10) := cubicRecordResidue S I c ⁻¹' {z.2}

theorem bodyRecordSet_measurable (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) :
    MeasurableSet (bodyRecordSet S c I z) := by
  have he : bodyRecordSet S c I z=
      ⋂ v : CubicRecordPlaces S I,(fun y : AdelicVectors K 10=>y v.val) ⁻¹'
        (localVectorResidue v.val 10 (cubicRecordOrders S I c v) ⁻¹' {z.2 v}) := by
    ext y
    simp only [bodyRecordSet,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
    exact funext_iff
  rw [he]
  exact MeasurableSet.iInter (fun v=>(localVectorResidue_fiber_measurable _ _ _ _).preimage
    (measurable_pi_apply v.val))

theorem bodyRecordSet_mass (q : CubicAdelicClass K)
    (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) :
    let β := cubicNormalizedVectorChange q
    (twistedVectorLaw β).real
      (twistedResidue β (CubicRecordPlaces S I) (cubicRecordOrders S I c) ⁻¹' {z.2})=
    (vectorLaw K 10).real (bodyRecordSet S c I z) := by
  intro β
  rw [Measure.real_def,Measure.real_def,twistedVectorLaw,(twistedVectorEquiv β).map_apply]
  congr 2
  ext x
  change cubicRecordResidue S I c ((twistedVectorEquiv β).symm (twistedVectorEquiv β x))=z.2 ↔ _
  rw [MeasurableEquiv.symm_apply_apply]
  rfl

def bodyFiniteTrunc (Y : ℝ) (y : AdelicVectors K 10) : ℝ :=
  ternaryCubicDeltaStarData.truncatedWeight S Y
    (signedRecordWeight S (cubicRecordPlaceWeight a) (fun x J=>w (cubicBodyLabels c x J))) y

def bodyFiniteBranch (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) :
    AdelicVectors K 10→ℝ :=
  (bodyRecordSet S c I z).indicator (fun _=>cubicRecordCoefficient a S I c w z)

theorem bodyFiniteBranch_integrable (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) :
    Integrable (bodyFiniteBranch a S c w I z) (vectorLaw K 10) :=
  (integrable_const _).indicator (bodyRecordSet_measurable S c I z)

theorem bodyFiniteBranch_integral (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) :
    (∫ y,bodyFiniteBranch a S c w I z y ∂vectorLaw K 10)=
      cubicRecordCoefficient a S I c w z * (vectorLaw K 10).real (bodyRecordSet S c I z) := by
  rw [bodyFiniteBranch,integral_indicator (bodyRecordSet_measurable S c I z),
    setIntegral_const,smul_eq_mul,mul_comm]

theorem bodyAux_total (p : ArchPair K) :
    cubicBodyAux c (fun _ : (Unit × ArchPair K) × Unit=>True) w (fun _=>()) p =
      fun x J=>w (cubicBodyLabels c x J) := by
  funext x J
  simp [cubicBodyAux]

theorem bodyFiniteTrunc_expansion (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v) (hc : 6 ≤ c)
    (Y : ℝ) (y : AdelicVectors K 10) (hy : cubicRecordGood y) :
    bodyFiniteTrunc a S c w Y y=
      ∑ I∈(finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z,bodyFiniteBranch a S c w I z y := by
  have h := cubicRecordPointTerm_expansion a S c (fun _ : (Unit × ArchPair K) × Unit=>True)
    w (fun _=>()) 0 hInv hc y hy Y
  simpa only [bodyFiniteTrunc,bodyAux_total,cubicRecordPointTerm,bodyFiniteBranch,bodyRecordSet,
    Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff,exists_const,true_and,and_true,ite_true] using h

theorem bodyFiniteTrunc_integral (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v) (hc : 6 ≤ c) (Y : ℝ) :
    Integrable (bodyFiniteTrunc a S c w Y) (vectorLaw K 10) ∧
    (∫ y,bodyFiniteTrunc a S c w Y y ∂vectorLaw K 10)=
      ∑ I∈(finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z,cubicRecordCoefficient a S I c w z * (vectorLaw K 10).real (bodyRecordSet S c I z) := by
  let (I : NonzeroIntegralIdeal K) : Fintype (CubicRecordCylinders S I c) :=
    @Fintype.ofFinite _ (cubicRecordCylinders_finite S I c)
  let T := (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset
  let f (I : NonzeroIntegralIdeal K) (y : AdelicVectors K 10) :=
    ∑ z,bodyFiniteBranch a S c w I z y
  have he : bodyFiniteTrunc a S c w Y=ᵐ[vectorLaw K 10] fun y=>∑ I∈T,f I y := by
    filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
    rw [bodyFiniteTrunc_expansion a S c w hInv hc Y y hy]
    simp_rw [finsum_eq_sum_of_fintype]
    rfl
  have hi (I : NonzeroIntegralIdeal K) : Integrable (f I) (vectorLaw K 10) :=
    integrable_finsetSum _ (fun z _=>bodyFiniteBranch_integrable a S c w I z)
  refine ⟨(integrable_finsetSum _ (fun I _=>hi I)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun I _=>hi I)]
  refine Finset.sum_congr rfl fun I _=>?_
  unfold f
  rw [integral_finsetSum _ (fun z _=>bodyFiniteBranch_integrable a S c w I z),
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun z _=>bodyFiniteBranch_integral a S c w I z

end
section
variable {K : Type} [Field K] [NumberField K]
variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ) (w : CubicBodyLabels K c→ℝ)

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hS : quarticWeightExceptionalPlaces a ⊆ S)

def bodyFullLabel (y : AdelicVectors K 10)
    : CubicBodyLabels K c :=
  cubicBodyLabels c y (S∪ternaryCubicDeltaStarData.activePrimes S y)

def bodyFiniteFull (y : AdelicVectors K 10)
    : ℝ :=
  cubicFullVectorWeight a y * w (bodyFullLabel S c y)

include hInv hs hS in
theorem bodyFiniteFull_eq (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    :
      bodyFiniteFull a S c w y=
      signedRecordWeight S (cubicRecordPlaceWeight a) (fun x J=>w (cubicBodyLabels c x J))
        y (ternaryCubicDeltaStarData.activePrimes S y) := by
  rw [ternaryCubicDeltaStarData.signedRecordWeight_full,bodyFiniteFull,
    cubicFullVectorWeight_eq_active hInv hs a y hy.1 hy.2 S hS]
  rfl

include hInv hs hS in
theorem bodyFiniteTrunc_eventually (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    :
    ∀ᶠ Y : ℝ in atTop,bodyFiniteTrunc a S c w Y y=
      bodyFiniteFull a S c w y := by
  let A := ternaryCubicDeltaStarData.activePrimes S y
  let N := (ternaryCubicDeltaStarData.selectedIdeal S y A).val.absNorm
  filter_upwards [eventually_ge_atTop (N:ℝ)] with Y h
  rw [bodyFiniteFull_eq a S c w hInv hs hS y hy,bodyFiniteTrunc,truncatedWeight]
  rw [←recordDifference_exact A (signedRecordWeight S (cubicRecordPlaceWeight a)
    (fun x J=>w (cubicBodyLabels c x J)) y)]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro T hT
  exact (Nat.cast_le.mpr (ternaryCubicDeltaStarData.selectedIdeal_norm_mono S y
    (Finset.mem_powerset.mp hT))).trans h

include hInv hs hS in
theorem bodyFiniteFull_integrable (hc : 6 ≤ c)
    (hw : ∀ l,|w l|≤1)
    :
    Integrable (fun y => bodyFiniteFull a S c w y) (vectorLaw K 10) := by
  have hm : AEStronglyMeasurable (fun y => bodyFiniteFull a S c w y) (vectorLaw K 10) := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
      (fun Y=>(bodyFiniteTrunc_integral a S c w hInv hc Y).1.1)
    filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
    exact tendsto_const_nhds.congr' ((bodyFiniteTrunc_eventually a S c w hInv hs hS y hy).mono (fun _ h=>h.symm))
  refine (integrable_const (1:ℝ)).mono' hm ?_
  filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
  rw [Real.norm_eq_abs,bodyFiniteFull_eq a S c w hInv hs hS y hy]
  exact signedRecordWeight_abs _ _ _ (cubicRecordPlaceWeight_abs a) (fun x J=>hw _) _ _

def bodyRecordPenalty (Y : ℝ)
    : ℝ :=
  (∑' I,ternaryCubicDeltaStarData.weightedRecordMass S I)/Y^(1/48:ℝ)

theorem bodyRecordPenalty_nonneg (Y : ℝ) (hY : 0<Y)
    : 0≤bodyRecordPenalty S Y :=
  div_nonneg (tsum_nonneg (ternaryCubicDeltaStarData.weightedRecordMass_nonneg _))
    (Real.rpow_pos_of_pos hY _).le

include hInv hs hS in
theorem bodyFiniteFull_penalty (hc : 6 ≤ c) (hw : ∀ l,|w l|≤1)
    (Y : ℝ) (hY : 0<Y)
    :
    |(∫ y,bodyFiniteFull a S c w y ∂vectorLaw K 10)-
      ∫ y,bodyFiniteTrunc a S c w Y y ∂vectorLaw K 10| ≤
      bodyRecordPenalty S Y := by
  have h := cubicActualRecordWeight_tail hInv hs a Y hY
    (fun y J => w (cubicBodyLabels c y J)) (fun _ _ => hw _) S hS
  dsimp only at h
  rw [←integral_sub (bodyFiniteFull_integrable a S c w hInv hs hS hc hw)
    (bodyFiniteTrunc_integral a S c w hInv hc Y).1,←Real.norm_eq_abs]
  apply (norm_integral_le_lintegral_norm _).trans
  rw [←ENNReal.toReal_ofReal (bodyRecordPenalty_nonneg S Y hY)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  simp only [Real.norm_eq_abs]
  exact h

end

end SelmerRank.CubicPoint
