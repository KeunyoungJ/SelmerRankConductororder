import SelmerRank.QuarticLocalHaarPushforward
import SelmerRank.QuarticHaarEulerProduct
import SelmerRank.InfiniteProductDensity

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory Set Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticFiniteDensity (a : IntegralContent K) : AdelicVectors K 5→ℝ≥0∞ :=
  infiniteProductDensity (fun v x=>ENNReal.ofReal (quarticMeasurablePlaceWeight v a x))

theorem quarticFiniteDensity_ae (a : IntegralContent K) :
    quarticFiniteDensity a =ᵐ[vectorLaw K 5]
      fun x=>ENNReal.ofReal (quarticFullVectorWeight a x) := by
  filter_upwards [quarticFullVectorWeight_ae_finset a] with x hx
  obtain ⟨T,hT,hprod⟩ := hx
  let w (v : FinitePrime K) := ENNReal.ofReal (quarticMeasurablePlaceWeight v a (x v))
  have hw (v : FinitePrime K) : w v≤1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (quarticMeasurablePlaceWeight_mem_Icc v a (x v)).2
  rw [hprod,ENNReal.ofReal_prod_of_nonneg (fun v _=>(quarticMeasurablePlaceWeight_mem_Icc v a (x v)).1)]
  change (⨅ U : Finset (FinitePrime K),∏ v∈U,w v)=∏ v∈T,w v
  apply le_antisymm (iInf_le _ T)
  apply le_iInf
  intro U
  have h : (∏ v∈U∪T,w v)≤∏ v∈U,w v :=
    Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left (fun v _ _=>hw v)
  rw [←Finset.prod_subset Finset.subset_union_right (fun v _ hv=>by simp [w,hT v hv])] at h
  exact h

abbrev QuarticFinitePairSpace (K : Type) [Field K] [NumberField K] :=
  ∀ v : FinitePrime K, Fin 2→LocalField v

def quarticFinitePairMap (x : AdelicVectors K 5) : QuarticFinitePairSpace K :=
  fun v=>quarticLocalVectorPair v (x v)

theorem quarticFinitePairMap_measurable : Measurable (quarticFinitePairMap (K:=K)) :=
  Measurable.of_eval (fun v=>(quarticLocalVectorPair_continuous v).measurable.comp (measurable_pi_apply v))

def quarticCompletedLocalPairLaw (v : FinitePrime K) : Measure (Fin 2→LocalField v) :=
  (localPairHaar v).map (quarticIntegralPairCast v)

instance quarticCompletedLocalPairLaw_probability (v : FinitePrime K) :
    IsProbabilityMeasure (quarticCompletedLocalPairLaw v) := by
  constructor
  rw [quarticCompletedLocalPairLaw,Measure.map_apply (quarticIntegralPairCast_continuous v).measurable
    MeasurableSet.univ,preimage_univ,measure_univ]

def quarticCompletedPairLaw (K : Type) [Field K] [NumberField K] : Measure (QuarticFinitePairSpace K) :=
  Measure.infinitePi quarticCompletedLocalPairLaw

def quarticFiniteContentBase (a : IntegralContent K) : Set (QuarticFinitePairSpace K) :=
  Set.univ.pi (fun v=>quarticLocalInvariantBase v (contentAt a v).toNat)

theorem quarticCompletedLocalPairLaw_restrict (a : IntegralContent K) (v : FinitePrime K) :
    (quarticCompletedLocalPairLaw v).restrict (quarticLocalInvariantBase v (contentAt a v).toNat)=
      (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v (contentAt a v).toNat) := by
  rw [quarticCompletedLocalPairLaw,Measure.restrict_map (quarticIntegralPairCast_continuous v).measurable
    (quarticLocalInvariantBase_isOpen v _).measurableSet,quarticIntegralPairCast_map_base]

theorem quarticLocalPushforwardFactor_le_one (v : FinitePrime K) :
    quarticLocalPushforwardFactor v≤1 := by
  have hn : ‖(1536:LocalField v)‖≤1 := by
    rw [show ‖(1536:LocalField v)‖=(primeNorm v)^(-(localNatOrder v (1536:LocalIntegers v):ℤ)) from
      localField_norm_integral v 1536 (localNatCast_ne_zero v (by decide : (1536:ℕ)≠0))]
    exact zpow_le_one_of_nonpos₀ (le_of_lt (primeNorm_gt_one v)) (neg_nonpos.mpr (Int.natCast_nonneg _))
  have hp : 0≤1-(primeNorm v)⁻¹^2 := by
    have hi : (primeNorm v)⁻¹<1 := (inv_lt_one₀ (zero_lt_one.trans (primeNorm_gt_one v))).2
      (primeNorm_gt_one v)
    exact sub_nonneg.mpr (pow_lt_one₀ (inv_nonneg.mpr (zero_lt_one.trans (primeNorm_gt_one v)).le) hi (by decide : 2≠0)).le
  exact (mul_le_mul hn (sub_le_self _ (sq_nonneg _)) hp zero_le_one).trans_eq (one_mul 1)

theorem quarticFinitePushforwardFactor_tprod :
    (∏' v : FinitePrime K,ENNReal.ofReal (quarticLocalPushforwardFactor v))=
      ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) := by
  apply HasProd.tprod_eq
  have h := (quarticLocalPushforwardFactor_product (K:=K)).1
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr (fun s=>by
    simp only [Function.comp_apply,ENNReal.ofReal_prod_of_nonneg
      (fun v _=>(quarticLocalPushforwardFactor_pos v).le)])

theorem quarticFiniteHaar_box (a : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (D : ∀ v : FinitePrime K,Set (Fin 2→LocalField v)) (hD : ∀ v,MeasurableSet (D v)) :
    Measure.map quarticFinitePairMap ((vectorLaw K 5).withDensity (quarticFiniteDensity a))
        (Set.univ.pi D)=
      (ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v)) *
        ((quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a)) (Set.univ.pi D) := by
  let := finitePrime_countable (K:=K)
  let B (v : FinitePrime K) := quarticLocalInvariantBase v (contentAt a v).toNat
  let w (v : FinitePrime K) (x : Fin 5→LocalIntegers v) :=
    ENNReal.ofReal (quarticMeasurablePlaceWeight v a x)
  let P (v : FinitePrime K) := quarticLocalVectorPair v ⁻¹' D v
  have hπ := quarticFinitePairMap_measurable (K:=K)
  have hpre : quarticFinitePairMap ⁻¹' (Set.univ.pi D)=Set.univ.pi P := by
    ext x
    rfl
  have hP (v : FinitePrime K) : MeasurableSet (P v) :=
    (hD v).preimage (quarticLocalVectorPair_continuous v).measurable
  have hB (v : FinitePrime K) : MeasurableSet (B v) :=
    (quarticLocalInvariantBase_isOpen v _).measurableSet
  have hloc (v : FinitePrime K) :
      (∫⁻ x in P v,w v x ∂localVectorHaar v 5)=
        ENNReal.ofReal (quarticLocalPushforwardFactor v) * quarticCompletedLocalPairLaw v (D v∩B v) := by
    have h := congrArg (fun μ : Measure (Fin 2→LocalField v)=>μ (D v))
      (quarticLocalHaar_pushforward v a hI hM)
    rw [←quarticCompletedLocalPairLaw_restrict a v,
      Measure.map_apply (quarticLocalVectorPair_continuous v).measurable (hD v),
      withDensity_apply _ (hP v),Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hD v)] at h
    exact h
  have hw₁ (v : FinitePrime K) (x : Fin 5→LocalIntegers v) : w v x≤1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (quarticMeasurablePlaceWeight_mem_Icc v a x).2
  rw [Measure.map_apply hπ (MeasurableSet.univ_pi hD),hpre,withDensity_apply _ (MeasurableSet.univ_pi hP)]
  change (∫⁻ x in Set.univ.pi P,infiniteProductDensity w x ∂Measure.infinitePi _)=_
  rw [setLIntegral_infiniteProductDensity _ w P
    (fun v=>(quarticMeasurablePlaceWeight_measurable v a).ennreal_ofReal) hw₁ hP]
  simp_rw [hloc]
  let k (v : FinitePrime K) := ENNReal.ofReal (quarticLocalPushforwardFactor v)
  let m (v : FinitePrime K) := quarticCompletedLocalPairLaw v (D v∩B v)
  have hk (v : FinitePrime K) : k v≤1 := by
    rw [show k v=ENNReal.ofReal (quarticLocalPushforwardFactor v) from rfl,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (quarticLocalPushforwardFactor_le_one v)
  have hm (v : FinitePrime K) : m v≤1 := MeasureTheory.prob_le_one
  change (∏' v : FinitePrime K,k v*m v)=_
  rw [ennreal_tprod_mul_of_le_one _ _ hk hm,show (∏' v : FinitePrime K,k v)=_ from quarticFinitePushforwardFactor_tprod (K:=K),
    Measure.restrict_apply (MeasurableSet.univ_pi hD),quarticFiniteContentBase,←Set.pi_inter_distrib,
    quarticCompletedPairLaw,Measure.infinitePi_pi_univ _ (fun v=>(hD v).inter (hB v))]

theorem quarticFiniteHaar_pushforward (a : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    Measure.map quarticFinitePairMap ((vectorLaw K 5).withDensity
      (fun x=>ENNReal.ofReal (quarticFullVectorWeight a x))) =
      ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  let := finitePrime_countable (K:=K)
  rw [←withDensity_congr_ae (quarticFiniteDensity_ae a)]
  let μ := (vectorLaw K 5).withDensity (quarticFiniteDensity a)
  have hμ : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    have h : (∫⁻ x,quarticFiniteDensity a x ∂vectorLaw K 5)≤1 :=
      (lintegral_mono (fun x=>infiniteProductDensity_le_one _ x)).trans_eq (by simp [vectorLaw])
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  let : IsFiniteMeasure (Measure.map quarticFinitePairMap μ) := μ.isFiniteMeasure_map _
  apply measure_eq_of_pi_boxes
  intro D hD
  rw [Measure.smul_apply,smul_eq_mul]
  exact quarticFiniteHaar_box a hI hM D hD

end SelmerRank
