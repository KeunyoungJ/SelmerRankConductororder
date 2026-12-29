import SelmerRank.CubicLocalCalibration
import SelmerRank.CubicLocalCellMass
import SelmerRank.CubicConductorLabels
import SelmerRank.CubicShellIntegral
import SelmerRank.QuarticFinitePairNormalization
import SelmerRank.QuarticConductorReal
import SelmerRank.RawCellData
import SelmerRank.RecordEvents
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The finite product of the cubic weights and the conductor record.
All local conditions on the normalized pair use the same pair space as
the raw count. The only patch identity required below is stated with
the actual cubic weight on the original ten coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField MeasureTheory Set Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.CubicFiniteProduct
open CubicLocalCalibration CubicLocalChange CubicPoint
variable {K : Type} [Field K] [NumberField K] (w : FinitePrime K)

theorem weight_eventually_constant (hI : FisherCubicDiscriminantInvariant w)
    (a : IntegralContent K) (x : Fin 10 → LocalIntegers w)
    (hx : ternaryCubicDeltaStarData.eval x ≠ 0) :
    cubicVectorPlaceWeight w a =ᶠ[𝓝 x] fun _ => cubicVectorPlaceWeight w a x := by
  let j := 6 * (1 + localNatOrder w (ternaryCubicDeltaStarData.eval x))
  let S := localVectorResidue w 10 j ⁻¹' {localVectorResidue w 10 j x}
  have hS : S ∈ 𝓝 x := (localVectorResidue_fiber_open w 10 j _).mem_nhds (by simp)
  filter_upwards [hS] with z hz
  have he : localVectorCongruent w x z j := by
    intro i
    exact Ideal.Quotient.eq.mp (congrFun
      (show localVectorResidue w 10 j z = localVectorResidue w 10 j x from hz) i).symm
  exact (cubicVectorPlaceWeight_scaled_precision w hI a x z hx j le_rfl he).2.2.symm

theorem weight_measurable (hI : FisherCubicDiscriminantInvariant w) (a : IntegralContent K) :
    Measurable (weight w a) := by
  let S : Set (Fin 10 → LocalIntegers w) := {x | ternaryCubicDeltaStarData.eval x ≠ 0}
  have hS : IsOpen S := isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval _)
  have hc : ContinuousOn (cubicVectorPlaceWeight w a) S :=
    fun x hx => (weight_eventually_constant w hI a x hx).continuousAt.continuousWithinAt
  have he : S.piecewise (cubicVectorPlaceWeight w a) (fun _ => 0) =
      cubicVectorPlaceWeight w a := by
    funext x
    by_cases hx : x ∈ S
    · exact piecewise_eq_of_mem _ _ _ hx
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      change ¬ ternaryCubicDeltaStarData.eval x ≠ 0 at hx
      exact (ite_eq_right (fun h => hx h.1)).symm
  have hm := hc.measurable_piecewise (continuous_const (y:=(0:ℝ))).continuousOn hS.measurableSet
  rw [he] at hm
  exact hm.ennreal_ofReal

theorem weight_le_one (a : IntegralContent K) (x : Fin 10 → LocalIntegers w) :
    weight w a x ≤ 1 := by
  rw [weight,←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (cubicVectorPlaceWeight_mem_Icc w a x).2

theorem factor_le_one : factor w ≤ 1 := by
  have hn : ‖(12:LocalField w)‖ ≤ 1 := by
    rw [show ‖(12:LocalField w)‖ = (primeNorm w)^(-(localNatOrder w 12:ℤ)) from
      localField_norm_integral w 12 (localNatCast_ne_zero w (by decide : (12:ℕ)≠0))]
    exact zpow_le_one_of_nonpos₀ (primeNorm_gt_one w).le (neg_nonpos.mpr (Int.natCast_nonneg _))
  rw [factor,groupVolume_eq]
  exact (mul_le_of_le_one_left (representationGoodFactor_pos (primeNorm_gt_one w) 3).le hn).trans
    (representationGoodFactor_le_one (primeNorm_gt_one w) 3)

theorem integral_of_patches (a : IntegralContent K) (h : Patches w a) :
    (∫⁻ x, weight w a x ∂localVectorHaar w 10) = ENNReal.ofReal (factor w) *
      ENNReal.ofReal (1/primeNorm w^(10*(contentAt a w).toNat) * (1-1/primeNorm w^10)) := by
  let c := (contentAt a w).toNat
  have ht : localFieldVectorHaar w 2 (quarticLocalInvariantBase w c) ≠ ⊤ := by
    have he := congrArg (fun μ : Measure (Fin 2 → LocalField w) => μ Set.univ)
      (quarticIntegralPairCast_map_base w c)
    rw [Measure.map_apply (quarticIntegralPairCast_continuous w).measurable MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at he
    rw [←he]
    exact measure_ne_top _ _
  have he := congrArg (fun μ : Measure (Fin 2 → LocalField w) => μ Set.univ) (map_of_patches w a h)
  rw [Measure.map_apply (vectorPair_measurable w) MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.smul_apply,
    smul_eq_mul,Measure.restrict_apply_univ] at he
  rw [he,←quarticLocalInvariantBase_mass,Measure.real_def,ENNReal.ofReal_toReal ht]
  rfl

def density (a : IntegralContent K) : AdelicVectors K 10 → ℝ≥0∞ :=
  infiniteProductDensity (fun v => weight v a)

def pairMap (x : AdelicVectors K 10) : QuarticFinitePairSpace K :=
  fun v => vectorPair v (x v)

theorem pairMap_measurable : Measurable (pairMap (K:=K)) :=
  Measurable.of_eval (fun v => (vectorPair_measurable v).comp (measurable_pi_apply v))

theorem factor_tprod :
    (∏' v : FinitePrime K, ENNReal.ofReal (factor v)) =
      ENNReal.ofReal (∏' v : FinitePrime K, factor v) := by
  apply HasProd.tprod_eq
  have h := (factor_product (K:=K)).1
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr (fun s => by
    simp only [Function.comp_apply,ENNReal.ofReal_prod_of_nonneg (fun v _ => (factor_pos v).le)])

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (a : IntegralContent K) (hPatch : ∀ v, Patches v a)

include hInv hs in
theorem density_ae :
    density a =ᵐ[vectorLaw K 10] fun x => ENNReal.ofReal (cubicFullVectorWeight a x) := by
  filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with x hx
  let S := quarticWeightExceptionalPlaces a
  let T := S ∪ ternaryCubicDeltaStarData.activePrimes S x
  let u (v : FinitePrime K) := weight v a (x v)
  have hu (v : FinitePrime K) : u v ≤ 1 := weight_le_one v a _
  have ht (v : FinitePrime K) (hv : v ∉ T) : u v = 1 := by
    have he : cubicRecordPlaceWeight a x v = 1 := by
      by_contra h
      exact hv (cubicRecordPlaceWeight_support hInv hs a x hx.1 hx.2 S (Finset.Subset.refl _) h)
    exact (congrArg ENNReal.ofReal he).trans ENNReal.ofReal_one
  rw [cubicFullVectorWeight_eq_active hInv hs a x hx.1 hx.2 S (Finset.Subset.refl _),
    ENNReal.ofReal_prod_of_nonneg (fun v _ => (show 0 ≤ cubicRecordPlaceWeight a x v from
      (cubicVectorPlaceWeight_mem_Icc v a (x v)).1))]
  change (⨅ U : Finset (FinitePrime K), ∏ v ∈ U, u v) = ∏ v ∈ T, u v
  apply le_antisymm (iInf_le _ T)
  apply le_iInf
  intro U
  have h : (∏ v ∈ U∪T, u v) ≤ ∏ v ∈ U, u v :=
    Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left (fun v _ _ => hu v)
  rw [←Finset.prod_subset Finset.subset_union_right (fun v _ hv => ht v hv)] at h
  exact h

include hInv hPatch in
theorem box
    (D : ∀ v : FinitePrime K,Set (Fin 2→LocalField v)) (hD : ∀ v,MeasurableSet (D v)) :
    Measure.map pairMap ((vectorLaw K 10).withDensity (density a))
        (Set.univ.pi D)=
      (ENNReal.ofReal (∏' v : FinitePrime K,factor v)) *
        ((quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a)) (Set.univ.pi D) := by
  let := finitePrime_countable (K:=K)
  let B (v : FinitePrime K) := quarticLocalInvariantBase v (contentAt a v).toNat
  let w (v : FinitePrime K) (x : Fin 10→LocalIntegers v) :=
    weight v a x
  let P (v : FinitePrime K) := vectorPair v ⁻¹' D v
  have hπ := pairMap_measurable (K:=K)
  have hpre : pairMap ⁻¹' (Set.univ.pi D)=Set.univ.pi P := by
    ext x
    rfl
  have hP (v : FinitePrime K) : MeasurableSet (P v) :=
    (hD v).preimage (vectorPair_measurable v)
  have hB (v : FinitePrime K) : MeasurableSet (B v) :=
    (quarticLocalInvariantBase_isOpen v _).measurableSet
  have hloc (v : FinitePrime K) :
      (∫⁻ x in P v,w v x ∂localVectorHaar v 10)=
        ENNReal.ofReal (factor v) * quarticCompletedLocalPairLaw v (D v∩B v) := by
    have h := congrArg (fun μ : Measure (Fin 2→LocalField v)=>μ (D v))
      (map_of_patches v a (hPatch v))
    rw [baseSet,←quarticCompletedLocalPairLaw_restrict a v,
      Measure.map_apply (vectorPair_measurable v) (hD v),
      withDensity_apply _ (hP v),Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hD v)] at h
    exact h
  have hw₁ (v : FinitePrime K) (x : Fin 10→LocalIntegers v) : w v x≤1 := by
    exact weight_le_one v a x
  rw [Measure.map_apply hπ (MeasurableSet.univ_pi hD),hpre,withDensity_apply _ (MeasurableSet.univ_pi hP)]
  change (∫⁻ x in Set.univ.pi P,infiniteProductDensity w x ∂Measure.infinitePi _)=_
  rw [setLIntegral_infiniteProductDensity _ w P
    (fun v=>weight_measurable v (hInv v) a) hw₁ hP]
  simp_rw [hloc]
  let k (v : FinitePrime K) := ENNReal.ofReal (factor v)
  let m (v : FinitePrime K) := quarticCompletedLocalPairLaw v (D v∩B v)
  have hk (v : FinitePrime K) : k v≤1 := by
    rw [show k v=ENNReal.ofReal (factor v) from rfl,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (factor_le_one v)
  have hm (v : FinitePrime K) : m v≤1 := MeasureTheory.prob_le_one
  change (∏' v : FinitePrime K,k v*m v)=_
  rw [ennreal_tprod_mul_of_le_one _ _ hk hm,show (∏' v : FinitePrime K,k v)=_ from factor_tprod (K:=K),
    Measure.restrict_apply (MeasurableSet.univ_pi hD),quarticFiniteContentBase,←Set.pi_inter_distrib,
    quarticCompletedPairLaw,Measure.infinitePi_pi_univ _ (fun v=>(hD v).inter (hB v))]

include hInv hs hPatch in
theorem pushforward :
    Measure.map pairMap ((vectorLaw K 10).withDensity
      (fun x=>ENNReal.ofReal (cubicFullVectorWeight a x))) =
      ENNReal.ofReal (∏' v : FinitePrime K,factor v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  let := finitePrime_countable (K:=K)
  rw [←withDensity_congr_ae (density_ae hInv hs a)]
  let μ := (vectorLaw K 10).withDensity (density a)
  have hμ : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    have h : (∫⁻ x,density a x ∂vectorLaw K 10)≤1 :=
      (lintegral_mono (fun x=>infiniteProductDensity_le_one _ x)).trans_eq (by simp [vectorLaw])
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  let : IsFiniteMeasure (Measure.map pairMap μ) := μ.isFiniteMeasure_map _
  apply measure_eq_of_pi_boxes
  intro D hD
  rw [Measure.smul_apply,smul_eq_mul]
  exact box hInv a hPatch D hD

def normalized := quarticNormalizeFinitePair a ∘ pairMap

theorem normalized_measurable : Measurable (normalized a) :=
  (quarticNormalizeFinitePair_measurable a).comp pairMap_measurable

def constant (K : Type) [Field K] [NumberField K] :=
  ENNReal.ofReal (∏' v : FinitePrime K,factor v)

def fullWeight (y : AdelicVectors K 10) := ENNReal.ofReal (cubicFullVectorWeight a y)

include hInv hs hPatch in
theorem normalized_pushforward :
    Measure.map (normalized a) ((vectorLaw K 10).withDensity (fullWeight a)) =
      (constant K * ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) •
        Measure.map quarticFinitePairCast
          ((rawPairHaarLaw K).restrict (Set.univ.pi (fun v => localGoodPair v))) := by
  have hN := quarticNormalizeFinitePair_measurable a
  rw [normalized,←Measure.map_map hN pairMap_measurable]
  unfold fullWeight constant
  rw [pushforward hInv hs a hPatch,Measure.map_smul _ hN.aemeasurable,
    quarticNormalizeFinitePair_map a CubicLocalChange.igusa,smul_smul,quarticFinitePairCast_map_primitive]

theorem conductor_pair {x : Fin 10 → LocalIntegers w} {p : LocalIntegers w × LocalIntegers w}
    (h : cubicConductorPair a w x p) :
    quarticPairDilation w (localUniformizerPow w (contentAt a w).toNat)⁻¹ (vectorPair w x) =
      quarticIntegralPairCast w p := by
  let : CharZero (LocalField w) := charZero_of_injective_algebraMap (algebraMap K (LocalField w)).injective
  let z := localUniformizerPow w (contentAt a w).toNat
  have hz : z ≠ 0 := localUniformizerPow_nonzero w _
  have hA : vectorPair w x 0 = z^4*(p.1:LocalField w) := by
    change ternaryCubicExplicitInvariantPair.evalA (fun i => (LocalIntegers w).subtype (x i)) / 6^4 = _
    rw [←ternaryCubicExplicitInvariantPair.evalA_map]
    change ((ternaryCubicExplicitInvariantPair.evalA x : LocalIntegers w):LocalField w) / 6^4 = _
    rw [h.1,show cubicConductorScale a w = 6*z from rfl]
    field_simp
  have hB : vectorPair w x 1 = z^6*(p.2:LocalField w) := by
    change ternaryCubicExplicitInvariantPair.evalB (fun i => (LocalIntegers w).subtype (x i)) / 6^6 = _
    rw [←ternaryCubicExplicitInvariantPair.evalB_map]
    change ((ternaryCubicExplicitInvariantPair.evalB x : LocalIntegers w):LocalField w) / 6^6 = _
    rw [h.2,show cubicConductorScale a w = 6*z from rfl]
    field_simp
  rw [quarticPairDilation_apply,hA,hB]
  change ![z⁻¹^4*(z^4*(p.1:LocalField w)),z⁻¹^6*(z^6*(p.2:LocalField w))] = _
  simp [quarticIntegralPairCast,hz,inv_pow]

include hInv hs in
theorem fullWeight_aemeasurable : AEMeasurable (fullWeight a) (vectorLaw K 10) := by
  let := finitePrime_countable (K:=K)
  have hd : Measurable (density a) :=
    infiniteProductDensity_measurable _ (fun v => weight_measurable v (hInv v) a)
  exact hd.aemeasurable.congr (density_ae hInv hs a)

/-- A measurable left inverse to the inclusion of the local integral pairs.
The extension away from the valuation ring does not affect the weighted law. -/
theorem retract_exists : ∃ r : QuarticFinitePairSpace K → FiniteLocalSpace K,
    Measurable r ∧ r ∘ quarticFinitePairCast = id := by
  choose r hr he using fun v : FinitePrime K =>
    (quarticIntegralPairCast_measurableEmbedding v).exists_measurable_extend measurable_id
      (fun _ => inferInstance)
  refine ⟨fun p v => r v (p v),Measurable.of_eval (fun v => (hr v).comp (measurable_pi_apply v)),?_⟩
  exact funext fun x => funext fun v => congrFun (he v) (x v)

def rawMap : AdelicVectors K 10 → FiniteLocalSpace K :=
  (retract_exists (K:=K)).choose ∘ normalized a

theorem rawMap_measurable : Measurable (rawMap a) :=
  retract_exists.choose_spec.1.comp (normalized_measurable a)

include hInv hs hPatch in
theorem raw_pushforward :
    Measure.map (rawMap a) ((vectorLaw K 10).withDensity (fullWeight a)) =
      (constant K * ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) •
        (rawPairHaarLaw K).restrict (Set.univ.pi (fun v => localGoodPair v)) := by
  obtain ⟨hr,he⟩ := (retract_exists (K:=K)).choose_spec
  rw [rawMap,←Measure.map_map hr (normalized_measurable a),
    normalized_pushforward hInv hs a hPatch,Measure.map_smul _ hr.aemeasurable,
    Measure.map_map hr quarticFinitePairCast_measurable,he,Measure.map_id]

include hInv hs in
theorem place_nonzero (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    (hw : cubicFullVectorWeight a y ≠ 0) (v : FinitePrime K) :
    cubicVectorPlaceWeight v a (y v) ≠ 0 := by
  let S := insert v (quarticWeightExceptionalPlaces a)
  have hS : quarticWeightExceptionalPlaces a ⊆ S := Finset.subset_insert _ _
  rw [cubicFullVectorWeight_eq_active hInv hs a y hy.1 hy.2 S hS] at hw
  exact fun h => hw (Finset.prod_eq_zero (Finset.mem_union_left _ (Finset.mem_insert_self v _)) h)

include hInv hs in
theorem rawMap_spec (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    (hw : cubicFullVectorWeight a y ≠ 0) :
    (∀ v, rawMap a y v ∈ localGoodPair v) ∧
      (∀ v, cubicConductorPair a v (y v) (rawMap a y v)) ∧
      normalized a y = quarticFinitePairCast (rawMap a y) := by
  have hc (v : FinitePrime K) : cubicVectorContent v a (y v) := by
    have h := place_nonzero hInv hs a y hy hw v
    by_contra hn
    exact h (ite_eq_right (fun hz => hn hz.2.1))
  choose p hp he using fun v => cubicConductorPair_exists a v (y v) (hy.1 v) (hc v)
  have h : normalized a y = quarticFinitePairCast p :=
    funext fun v => conductor_pair v a (he v)
  have hm : rawMap a y = p := by
    rw [rawMap,Function.comp_apply,h]
    exact congrFun (retract_exists (K:=K)).choose_spec.2 p
  rw [hm]
  exact ⟨hp,he,h⟩

include hInv hs hPatch in
theorem integral_raw (g : FiniteLocalSpace K → ℝ) (hg : Measurable g) :
    (∫ y, cubicFullVectorWeight a y * g (rawMap a y) ∂vectorLaw K 10) =
      (∏' v : FinitePrime K, factor v) * ((excessNorm a)^10)⁻¹ *
        ∫ p in Set.univ.pi (fun v => localGoodPair v), g p ∂rawPairHaarLaw K := by
  have hm := fullWeight_aemeasurable hInv hs a
  have hn : ∀ᵐ x ∂vectorLaw K 10, fullWeight a x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (∫ y, g (rawMap a y) ∂(vectorLaw K 10).withDensity (fullWeight a)) =
      ∫ y, cubicFullVectorWeight a y * g (rawMap a y) ∂vectorLaw K 10 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm hn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      change (fullWeight a y).toReal • g (rawMap a y) = cubicFullVectorWeight a y * g (rawMap a y)
      rw [fullWeight,ENNReal.toReal_ofReal (cubicFullVectorWeight_mem a y).1,smul_eq_mul])
  rw [←he,←integral_map (rawMap_measurable a).aemeasurable hg.aestronglyMeasurable,
    raw_pushforward hInv hs a hPatch,integral_smul_measure,ENNReal.toReal_mul,constant,
    ENNReal.toReal_ofReal (factor_product (K:=K)).2.le,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  rfl

variable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (c : ℕ)
    (hc : cubicConductorPrecision hC hS hP ≤ c)
    (S : Finset (FinitePrime K)) (hExc : quarticWeightExceptionalPlaces a ⊆ S)

def tag (l : CubicBodyLabels K c) : DiscConductorRecord K :=
  ⟨l.1,fun v => cubicConductorData a v.val hC c (l.2 v)⟩

theorem tag_norm (l : CubicBodyLabels K c) :
    recordQuotientNorm (tag a hC c l) = cubicConductorNorm a hC c l := by
  rw [recordQuotientNorm,show (tag a hC c l).1 = l.1 from rfl,←Finset.prod_attach l.1 (fun v => primeNorm v ^ recordQuotient (tag a hC c l) v)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [recordQuotient,dite_eq_left (show v.val ∈ (tag a hC c l).1 from v.property)]
  rfl

def event (r : DiscConductorRecord K) : Set (FiniteLocalSpace K) :=
  {p | (∀ v, p v ∈ localGoodPair v) ∧ localRecord hC S p = recordValue r}

include hS in
theorem event_measurable (r : DiscConductorRecord K) : MeasurableSet (event hC S r) := by
  let := finitePrime_countable (K:=K)
  have he : event hC S r = ⋂ v : FinitePrime K, (fun x : FiniteLocalSpace K => x v) ⁻¹'
      {p ∈ localGoodPair v | localRecordAt hC S v p = recordValue r v} := by
    ext x
    simp [event,localRecordAt_eq,funext_iff,forall_and]
  rw [he]
  exact MeasurableSet.iInter fun v =>
    (localRecordAt_fiber_measurable hC hS _ v _).preimage (measurable_pi_apply v)

def recordTest (u : DiscConductorRecord K → ℝ) (p : FiniteLocalSpace K) : ℝ :=
  ∑' r : DiscConductorRecord K, (event hC S r).indicator (fun _ => u r) p

include hS in
theorem recordTest_measurable (u : DiscConductorRecord K → ℝ) :
    Measurable (recordTest hC S u) := by
  let := discConductorRecord_countable (K:=K)
  exact Measurable.tsum (fun r => measurable_const.indicator (event_measurable hC hS S r))

theorem recordTest_eq (u : DiscConductorRecord K → ℝ) (p : FiniteLocalSpace K)
    (r : DiscConductorRecord K) (hp : p ∈ event hC S r) : recordTest hC S u p = u r := by
  rw [recordTest,tsum_eq_single r,Set.indicator_of_mem hp]
  intro s hs
  apply Set.indicator_of_notMem
  intro h
  exact hs (recordValue_injective (h.2.symm.trans hp.2))

include hInv hs hc hExc in
theorem rawMap_event (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    (hw : cubicFullVectorWeight a y ≠ 0) :
    rawMap a y ∈ event hC S (tag a hC c (bodyFullLabel S c y)) := by
  obtain ⟨hp,he,_⟩ := rawMap_spec hInv hs a y hy hw
  exact ⟨hp,(cubicConductorRecord_full a hC hS hP c hc S hExc y hy _ hp he).symm⟩

include hInv hs hc hExc hPatch in
/-- Arbitrary signed tests of the joint selected discriminant and
conductor record, with the prescribed content removed on the pair side. -/
theorem integral_record (u : DiscConductorRecord K → ℝ) :
    (∫ y, bodyFiniteFull a S c (u ∘ tag a hC c) y ∂vectorLaw K 10) =
      (∏' v : FinitePrime K, factor v) * ((excessNorm a)^10)⁻¹ *
        ∫ p in Set.univ.pi (fun v => localGoodPair v), recordTest hC S u p ∂rawPairHaarLaw K := by
  rw [←integral_raw hInv hs a hPatch _ (recordTest_measurable hC hS S u)]
  apply integral_congr_ae
  filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
  by_cases h : cubicFullVectorWeight a y = 0
  · simp [bodyFiniteFull,h]
  rw [bodyFiniteFull,Function.comp_apply,recordTest_eq hC S u _ _
    (rawMap_event hInv hs a hC hS hP c hc S hExc y hy h)]

include hInv hs hExc in
theorem rawMap_index (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    (hw : cubicFullVectorWeight a y ≠ 0) :
    ∃ i : PositiveSieveIndex K, rawMap a y ∈ quotientIndexEvent hC i := by
  obtain ⟨hp,he,_⟩ := rawMap_spec hInv hs a y hy hw
  have hf : {v | localQuotientVector hC (rawMap a y) v ≠ 0}.Finite := by
    apply (S ∪ ternaryCubicDeltaStarData.activePrimes S y).finite_toSet.subset
    intro v hv
    by_contra hn
    exact hv (cubicConductorPair_unselected a v hC S hExc y hy _ hp he hn)
  obtain ⟨i,hi⟩ := quotientVector_hasIndex hC (rawMap a y) hf
  exact ⟨i,(quotientIndexEvent_iff hC i _).mpr ⟨hp,hi⟩⟩

open QuarticArchChart

def shell (X Z : ℝ) (y : AdelicVectors K 10) : Set (ArchPair K) :=
  shellBase quarticConductorCutGraph a Z
    (cubicConductorParameter a hC c X (bodyFullLabel S c y))

def recordShellTest (X Z : ℝ) (u : (FinitePrime K → Option (ℕ × ℕ)) → ℝ)
    (r : DiscConductorRecord K) : ℝ :=
  u (recordValue r) * volume.real (shellBase quarticConductorCutGraph a Z
    ((excessNorm a)^12 * (X * recordQuotientNorm r)))

theorem shell_main_integral (X Z d : ℝ) (hZ : 0 < Z)
    (u : (FinitePrime K → Option (ℕ × ℕ)) → ℝ) :
    cubicShellHaarMain a S c quarticConductorCutGraph
      (fun l => u (cubicConductorRecord a hC c l)) (cubicConductorParameter a hC c X) d Z =
      cubicArchScale K d * ∫ y, bodyFiniteFull a S c
        (recordShellTest a X Z u ∘ tag a hC c) y ∂vectorLaw K 10 := by
  rw [cubicShellHaarMain,mul_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [bodyFiniteFull,cubicShellLabelWeight,Function.comp_apply,recordShellTest,
    tag_norm,cubicConductorParameter]
  have ht : recordValue (tag a hC c (bodyFullLabel S c y)) =
      cubicConductorRecord a hC c (bodyFullLabel S c y) := rfl
  rw [ht]
  field_simp [(QuarticPoint.bodyShellBound_pos a Z hZ).ne']

include hInv hs hc hExc hPatch in
theorem shell_main_record (X Z d : ℝ) (hZ : 0 < Z)
    (u : (FinitePrime K → Option (ℕ × ℕ)) → ℝ) :
    cubicShellHaarMain a S c quarticConductorCutGraph
      (fun l => u (cubicConductorRecord a hC c l)) (cubicConductorParameter a hC c X) d Z =
      cubicArchScale K d * ((∏' v : FinitePrime K, factor v) * ((excessNorm a)^10)⁻¹ *
        ∫ p in Set.univ.pi (fun v => localGoodPair v), recordTest hC S (recordShellTest a X Z u) p
          ∂rawPairHaarLaw K) := by
  rw [shell_main_integral a hC c S X Z d hZ u,
    integral_record hInv hs a hPatch hC hS hP c hc S hExc]

include hInv hs hc hExc in
theorem shell_volume (X Z : ℝ) (hZ : 0 < Z) (y : AdelicVectors K 10)
    (hy : cubicRecordGood y) (hw : cubicFullVectorWeight a y ≠ 0) :
    volume (shell a hC c S X Z y) + quarticCompletedPairVolumeIntegrand hC a X Z (normalized a y) =
      quarticCompletedPairVolumeIntegrand hC a X (2*Z) (normalized a y) := by
  obtain ⟨i,hi⟩ := rawMap_index hInv hs a hC S hExc y hy hw
  obtain ⟨_,he,hp⟩ := rawMap_spec hInv hs a y hy hw
  have ht := cubicConductorParameter_index a hC hS hP c hc X S hExc y hy _ i he hi
  rw [shell,bodyFullLabel,ht,hp,QuarticPoint.quarticCompletedPairVolumeIntegrand_index a hC X Z _ i hi,
    QuarticPoint.quarticCompletedPairVolumeIntegrand_index a hC X (2*Z) _ i hi,
    QuarticPoint.quarticConductorShell_add a Z hZ]

def cumulative (X Z : ℝ) (y : AdelicVectors K 10) : ℝ≥0∞ :=
  fullWeight a y * quarticCompletedPairVolumeIntegrand hC a X Z (normalized a y)

include hInv hs hPatch hS in
theorem cumulative_lintegral (X Z : ℝ) :
    (∫⁻ y, cumulative a hC X Z y ∂vectorLaw K 10) =
      constant K * ∫⁻ p, rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K := by
  let η := quarticCompletedPairVolumeIntegrand hC a X Z
  have hη : Measurable η := quarticCompletedPairVolumeIntegrand_measurable hC hS a X Z
  let := finitePrime_countable (K:=K)
  have hG : MeasurableSet (Set.univ.pi (fun v : FinitePrime K => localGoodPair v)) :=
    MeasurableSet.univ_pi localGoodPair_measurable
  have hw := fullWeight_aemeasurable hInv hs a
  have hf := normalized_measurable a
  have hm : AEMeasurable (η ∘ normalized a) (vectorLaw K 10) :=
    (hη.comp hf).aemeasurable
  rw [show (∫⁻ y, cumulative a hC X Z y ∂vectorLaw K 10) =
    (∫⁻ y, η (normalized a y) ∂(vectorLaw K 10).withDensity (fullWeight a)) from
      (lintegral_withDensity_eq_lintegral_mul₀ hw hm).symm,
    ←lintegral_map hη hf,normalized_pushforward hInv hs a hPatch,lintegral_smul_measure,
    lintegral_map hη quarticFinitePairCast_measurable]
  dsimp only [η]
  simp_rw [quarticCompletedPairVolumeIntegrand_cast]
  rw [lintegral_const_mul'' _ (actualPairVolumeIntegrand_measurable hC hS X Z |>.aemeasurable.congr
    (Filter.Eventually.of_forall fun x => (rawPairVolumeIntegrand_eq hC X Z x).symm)),
    ←lintegral_indicator hG,rawPairVolumeIntegrand_restrict_good]
  have hp : 0 < (excessNorm a)^10 := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _
  change (constant K * ENNReal.ofReal (((excessNorm a)^10)⁻¹)) *
    (ENNReal.ofReal ((excessNorm a)^10) * (∫⁻ p, rawPairVolumeIntegrand hC X Z p ∂rawPairHaarLaw K)) = _
  rw [mul_assoc (constant K),←mul_assoc (ENNReal.ofReal (((excessNorm a)^10)⁻¹)),
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one,one_mul]

include hInv hs hPatch hS in
theorem cumulative_law (X Z : ℝ) (hZ : 0 < Z) :
    let F := cumulative a hC X Z
    (∀ᵐ y ∂vectorLaw K 10, F y < ⊤) ∧
    Integrable (fun y => (F y).toReal) (vectorLaw K 10) ∧
    (∫ y, (F y).toReal ∂vectorLaw K 10) =
      (∏' v : FinitePrime K, factor v) * baseCovolume K * rawPairVolume hC X Z := by
  intro F
  have hm : AEMeasurable F (vectorLaw K 10) :=
    (fullWeight_aemeasurable hInv hs a).mul
      ((quarticCompletedPairVolumeIntegrand_measurable hC hS a X Z).comp
        (normalized_measurable a)).aemeasurable
  have hi := cumulative_lintegral hInv hs a hPatch hC hS X Z
  have hf : (∫⁻ y, F y ∂vectorLaw K 10) ≠ ⊤ := by
    exact hi.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (QuarticPoint.rawPairHaar_integral_finite hC X Z hZ))
  have ht := ae_lt_top' hm hf
  refine ⟨ht,integrable_toReal_of_lintegral_ne_top hm hf,?_⟩
  rw [integral_toReal hm ht,show F = cumulative a hC X Z from rfl,hi,constant,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (factor_product (K:=K)).2.le,rawPairVolume_integral hC hS X Z hZ,mul_assoc,
    mul_div_cancel₀ _ (baseCovolume_pos (K:=K)).ne']

include hInv hs hPatch hc hExc in
theorem ae_shell_real (X Z : ℝ) (hZ : 0 < Z) :
    ∀ᵐ y ∂vectorLaw K 10, cubicFullVectorWeight a y * volume.real (shell a hC c S X Z y) =
      (cumulative a hC X (2*Z) y).toReal - (cumulative a hC X Z y).toReal := by
  have hu := (cumulative_law hInv hs a hPatch hC hS X (2*Z) (by positivity)).1
  have hl := (cumulative_law hInv hs a hPatch hC hS X Z hZ).1
  filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide),hu,hl]
    with y hy htop hbot
  have he : ENNReal.ofReal (cubicFullVectorWeight a y) * volume (shell a hC c S X Z y) +
      cumulative a hC X Z y = cumulative a hC X (2*Z) y := by
    simp only [cumulative,fullWeight,←mul_add]
    by_cases hw : cubicFullVectorWeight a y = 0
    · simp [hw]
    exact congrArg (_ * ·) (shell_volume hInv hs a hC hS hP c hc S hExc X Z hZ y hy hw)
  have hfin := le_self_add (a:=ENNReal.ofReal (cubicFullVectorWeight a y) *
    volume (shell a hC c S X Z y)) (b:=cumulative a hC X Z y)
  have hft := (hfin.trans_lt (he.trans_lt htop)).ne
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hft hbot.ne,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (cubicFullVectorWeight_mem a y).1] at hr
  exact eq_sub_iff_add_eq.mpr hr

include hInv hs hPatch hc hExc in
theorem shell_real (X Z : ℝ) (hZ : 0 < Z) :
    (∫ y, cubicFullVectorWeight a y * volume.real (shell a hC c S X Z y) ∂vectorLaw K 10) =
      (∏' v : FinitePrime K, factor v) * baseCovolume K *
        (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z) := by
  obtain ⟨_,hu',hU⟩ := cumulative_law hInv hs a hPatch hC hS X (2*Z) (by positivity)
  obtain ⟨_,hl',hL⟩ := cumulative_law hInv hs a hPatch hC hS X Z hZ
  rw [mul_sub,←hU,←hL,←integral_sub hu' hl']
  exact integral_congr_ae (ae_shell_real hInv hs a hPatch hC hS hP c hc S hExc X Z hZ)

include hInv hs hPatch hc hExc in
theorem shell_main (X Z d : ℝ) (hZ : 0 < Z) :
    cubicShellHaarMain a S c quarticConductorCutGraph
      (fun _ => 1) (cubicConductorParameter a hC c X) d Z =
      cubicArchScale K d * ((∏' v : FinitePrime K, factor v) * baseCovolume K *
        (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z)) := by
  rw [←shell_real hInv hs a hPatch hC hS hP c hc S hExc X Z hZ,
    cubicShellHaarMain,mul_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [bodyFiniteFull,cubicShellLabelWeight,shell,one_mul]
  field_simp [(QuarticPoint.bodyShellBound_pos a Z hZ).ne']

section ArchNormalization

open QuarticPoint QuarticPGLChart NumberField.InfinitePlace NumberField.mixedEmbedding
attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper QuarticArchChart.completionCharZero mixedPlaceVolume_haar

def placeMass (v : InfinitePlace K) (d : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in CubicArchVolume.parameters d,
    ENNReal.ofReal (‖(CubicArchVolume.mat t).det⁻¹ ^ 3‖ ^ v.mult)
      ∂QuarticArchChart.vector (mixedPlaceVolume v) 8

def archParameterMass (K : Type) [Field K] [NumberField K] (d : ℝ) : ℝ≥0∞ :=
  ∏ v : InfinitePlace K, placeMass v d

omit [NumberField K] in
theorem norm_36 (v : InfinitePlace K) : ‖(36:v.Completion)‖ = (36:ℝ) := by
  rw [←(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _),map_ofNat]
  norm_num

omit [NumberField K] in
theorem place_mass (v : InfinitePlace K) (d : ℝ) :
    CubicArchVolume.factor (mixedPlaceVolume v) v.mult (CubicArchVolume.parameters d) =
      ENNReal.ofReal ((36:ℝ)^v.mult) * placeMass v d := by
  rw [CubicArchVolume.factor,placeMass,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [CubicArchVolume.density,norm_mul,norm_36,mul_pow,ENNReal.ofReal_mul (by positivity)]

theorem arch_factor (K : Type) [Field K] [NumberField K] (d : ℝ) :
    CubicArchVolume.archFactor K d =
      ENNReal.ofReal ((36:ℝ)^Module.finrank ℚ K) * archParameterMass K d := by
  simp_rw [CubicArchVolume.archFactor,place_mass,Finset.prod_mul_distrib]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
    Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
  rfl

def pairScale (K : Type) [Field K] [NumberField K] (d : ℝ) : ℝ :=
  (archParameterMass K d).toReal *
    (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 3) /
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^8

theorem scale_eq (K : Type) [Field K] [NumberField K] (d : ℝ) :
    (3:ℝ)⁻¹^Module.finrank ℚ K *
      (cubicArchScale K d * ((∏' v : FinitePrime K, factor v) * baseCovolume K)) =
        pairScale K d := by
  rw [cubicArchScale,arch_factor,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    baseCovolume,pairScale,←factor_global K]
  have ht : ((3:ℝ)⁻¹)^Module.finrank ℚ K * 36^Module.finrank ℚ K =
      12^Module.finrank ℚ K := by rw [←mul_pow]; norm_num
  have hcov := (integerLattice_covolume_pos (K:=K)).ne'
  rw [←ht]
  field_simp

theorem pairScale_pos {B d : ℝ} (h : CubicArchVolume.GoodWindow K B d) (hd : 0 < d) :
    0 < pairScale K d := by
  obtain ⟨h₀,h₁⟩ := CubicArchVolume.archFactor_spec h hd
  rw [←scale_eq,cubicArchScale]
  exact mul_pos (by positivity) (mul_pos (div_pos (ENNReal.toReal_pos h₀ h₁)
    (pow_pos integerLattice_covolume_pos _)) (mul_pos factor_product.2 baseCovolume_pos))

include hInv hs hPatch hc hExc in
theorem shell_normalized (X Z d : ℝ) (hZ : 0 < Z) :
    cubicShellMain a S c quarticConductorCutGraph
      (fun _ => 1) (cubicConductorParameter a hC c X) d Z =
        pairScale K d * (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z) := by
  rw [cubicShellMain,shell_main hInv hs a hPatch hC hS hP c hc S hExc X Z d hZ,←scale_eq]
  ring

end ArchNormalization

section SignedVolume

variable (u : (FinitePrime K → Option (ℕ × ℕ)) → ℝ) (hu : ∀ r, |u r| ≤ 1)

include hInv hs hPatch hc hExc in
theorem ae_event :
    ∀ᵐ p ∂(rawPairHaarLaw K).restrict (Set.univ.pi (fun v => localGoodPair v)),
      ∃ r, p ∈ event hC S r := by
  have hp : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  have hz : constant K * ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (factor_product (K:=K)).2).ne'
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hp 10))).ne'
  have hm : MeasurableSet {p | ∃ r, p ∈ event hC S r} := by
    let := discConductorRecord_countable (K:=K)
    rw [show {p | ∃ r, p ∈ event hC S r} = ⋃ r, event hC S r by ext; simp]
    exact MeasurableSet.iUnion (event_measurable hC hS S)
  rw [←Measure.ae_ennreal_smul_measure_iff hz,←raw_pushforward hInv hs a hPatch,
    ae_map_iff (rawMap_measurable a).aemeasurable hm,
    ae_withDensity_iff' (fullWeight_aemeasurable hInv hs a)]
  filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy hw
  exact ⟨_,rawMap_event hInv hs a hC hS hP c hc S hExc y hy
    (fun h => hw (by rw [fullWeight,h,ENNReal.ofReal_zero]))⟩

include hu in
theorem recordTest_bound (p : FiniteLocalSpace K) :
    ‖recordTest hC S (u ∘ recordValue) p‖ ≤ 1 := by
  by_cases h : ∃ r, p ∈ event hC S r
  · obtain ⟨r,hr⟩ := h
    rw [recordTest_eq _ _ _ _ r hr,Real.norm_eq_abs]
    exact hu _
  · push Not at h
    simp [recordTest,h]

def signedPairVolume (X Z : ℝ) : ℝ :=
  (∫ p, u (localRecord hC S p) * (rawPairVolumeIntegrand hC X Z p).toReal
    ∂rawPairHaarLaw K) / baseCovolume K

def signedCumulative (X Z : ℝ) (y : AdelicVectors K 10) : ℝ :=
  recordTest hC S (u ∘ recordValue) (rawMap a y) * (cumulative a hC X Z y).toReal

include hInv hs hPatch hc hExc in
theorem signedPairVolume_eq (X Z : ℝ) :
    baseCovolume K * signedPairVolume hC S u X Z =
      ∫ p in Set.univ.pi (fun v => localGoodPair v),
        recordTest hC S (u ∘ recordValue) p * (rawPairVolumeIntegrand hC X Z p).toReal
          ∂rawPairHaarLaw K := by
  let := finitePrime_countable (K:=K)
  have hG : MeasurableSet (Set.univ.pi (fun v : FinitePrime K => localGoodPair v)) :=
    MeasurableSet.univ_pi localGoodPair_measurable
  rw [signedPairVolume,mul_div_cancel₀ _ (baseCovolume_pos (K:=K)).ne']
  let f (p : FiniteLocalSpace K) :=
    u (localRecord hC S p) * (rawPairVolumeIntegrand hC X Z p).toReal
  have hh : (Set.univ.pi (fun v => localGoodPair v)).indicator f = f := by
    ext p
    by_cases hp : p ∈ Set.univ.pi (fun v => localGoodPair v)
    · rw [Set.indicator_of_mem hp]
    have hz := congrFun (rawPairVolumeIntegrand_restrict_good hC X Z) p
    rw [Set.indicator_of_notMem hp] at hz
    rw [Set.indicator_of_notMem hp,show f p = 0 by simp [f,←hz]]
  change (∫ p, f p ∂rawPairHaarLaw K) = _
  rw [←hh,integral_indicator hG]
  apply integral_congr_ae
  filter_upwards [ae_event hInv hs a hPatch hC hS hP c hc S hExc] with p hp
  obtain ⟨r,hr⟩ := hp
  dsimp only [f]
  rw [recordTest_eq hC S _ p r hr,hr.2]
  rfl

include hInv hs hPatch hc hExc hu in
theorem signedCumulative_law (X Z : ℝ) (hZ : 0 < Z) :
    Integrable (signedCumulative a hC S u X Z) (vectorLaw K 10) ∧
    (∫ y, signedCumulative a hC S u X Z y ∂vectorLaw K 10) =
      (∏' v : FinitePrime K, factor v) * baseCovolume K * signedPairVolume hC S u X Z := by
  have hm := recordTest_measurable hC hS S (u ∘ recordValue)
  have hη := (cumulative_law hInv hs a hPatch hC hS X Z hZ).2.1
  refine ⟨hη.bdd_mul (hm.comp (rawMap_measurable a)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => recordTest_bound hC S u hu _),?_⟩
  let g (p : FiniteLocalSpace K) :=
    recordTest hC S (u ∘ recordValue) p * (rawPairVolumeIntegrand hC X Z p).toReal
  have hg : Measurable g := by
    have hi : Measurable (rawPairVolumeIntegrand hC X Z) := by
      rw [funext (rawPairVolumeIntegrand_eq hC X Z)]
      exact actualPairVolumeIntegrand_measurable hC hS X Z
    exact hm.mul hi.ennreal_toReal
  have hp : 0 < (excessNorm a)^10 := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _
  have he : (∫ y, signedCumulative a hC S u X Z y ∂vectorLaw K 10) =
      (excessNorm a)^10 * ∫ y, cubicFullVectorWeight a y * g (rawMap a y) ∂vectorLaw K 10 := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
    rw [signedCumulative,cumulative,fullWeight,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (cubicFullVectorWeight_mem a y).1]
    by_cases hw : cubicFullVectorWeight a y = 0
    · simp [hw]
    rw [(rawMap_spec hInv hs a y hy hw).2.2,quarticCompletedPairVolumeIntegrand_cast,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le]
    dsimp only [g]
    ring
  rw [he,integral_raw hInv hs a hPatch g hg,mul_assoc (∏' v : FinitePrime K, factor v)
    (baseCovolume K),signedPairVolume_eq hInv hs a hPatch hC hS hP c hc S hExc u]
  dsimp only [g]
  have hn : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  field_simp

include hInv hs hPatch hc hExc hu in
theorem signed_shell_real (X Z : ℝ) (hZ : 0 < Z) :
    (∫ y, bodyFiniteFull a S c (recordShellTest a X Z u ∘ tag a hC c) y ∂vectorLaw K 10) =
      (∏' v : FinitePrime K, factor v) * baseCovolume K *
        (signedPairVolume hC S u X (2*Z) - signedPairVolume hC S u X Z) := by
  have h := signedCumulative_law hInv hs a hPatch hC hS hP c hc S hExc u hu X
  obtain ⟨hu',hU⟩ := h (2*Z) (by positivity)
  obtain ⟨hl',hL⟩ := h Z hZ
  rw [mul_sub,←hU,←hL,←integral_sub hu' hl']
  apply integral_congr_ae
  filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide),
    ae_shell_real hInv hs a hPatch hC hS hP c hc S hExc X Z hZ] with y hy he
  rw [signedCumulative,signedCumulative,←mul_sub,←he,bodyFiniteFull]
  by_cases hw : cubicFullVectorWeight a y = 0
  · simp [hw]
  rw [recordTest_eq hC S _ _ _ (rawMap_event hInv hs a hC hS hP c hc S hExc y hy hw)]
  simp only [Function.comp_apply,recordShellTest,tag_norm,shell,cubicConductorParameter]
  ring

include hInv hs hc hExc hu in
/-- The signed shell formula. Neither its scale nor its pair integral
depends on the ideal representing the content. -/
theorem shell_signed (hM : MattuckInput K) (X Z d : ℝ) (hZ : 0 < Z) :
    cubicShellMain a S c quarticConductorCutGraph
      (fun l => u (cubicConductorRecord a hC c l)) (cubicConductorParameter a hC c X) d Z =
        pairScale K d * (signedPairVolume hC S u X (2*Z) - signedPairVolume hC S u X Z) := by
  have hp := fun v => CubicLocalCellMass.patches v (hInv v) hM a
  rw [cubicShellMain,shell_main_integral a hC c S X Z d hZ u,
    signed_shell_real hInv hs a hp hC hS hP c hc S hExc u hu X Z hZ,←scale_eq]
  ring

include hInv hs hc hExc in
theorem shell_unweighted (hM : MattuckInput K) (X Z d : ℝ) (hZ : 0 < Z) :
    cubicShellMain a S c quarticConductorCutGraph
      (fun _ => 1) (cubicConductorParameter a hC c X) d Z =
        pairScale K d * (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z) :=
  shell_normalized hInv hs a (fun v => CubicLocalCellMass.patches v (hInv v) hM a)
    hC hS hP c hc S hExc X Z d hZ

end SignedVolume

end SelmerRank.CubicFiniteProduct
