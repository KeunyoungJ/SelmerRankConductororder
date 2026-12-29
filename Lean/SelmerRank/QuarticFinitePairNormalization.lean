import SelmerRank.QuarticFiniteHaarProduct
import SelmerRank.QuarticContentDilation
import SelmerRank.RawPairHaarIntegral

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField MeasureTheory Set Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticNormalizeFinitePair (a : IntegralContent K) (x : QuarticFinitePairSpace K) :
    QuarticFinitePairSpace K := fun v=>
  quarticPairDilation v (localUniformizerPow v (contentAt a v).toNat)⁻¹ (x v)

theorem quarticNormalizeFinitePair_measurable (a : IntegralContent K) :
    Measurable (quarticNormalizeFinitePair a) :=
  Measurable.of_eval (fun v=>(quarticPairDilation v _).continuous.measurable.comp (measurable_pi_apply v))

def quarticFinitePrimitiveBase (K : Type) [Field K] [NumberField K] : Set (QuarticFinitePairSpace K) :=
  Set.univ.pi (fun v=>quarticLocalInvariantBase v 0)

def quarticFinitePairCast (x : FiniteLocalSpace K) : QuarticFinitePairSpace K :=
  fun v=>quarticIntegralPairCast v (x v)

theorem quarticFinitePairCast_measurable : Measurable (quarticFinitePairCast (K:=K)) :=
  Measurable.of_eval (fun v=>(quarticIntegralPairCast_continuous v).measurable.comp (measurable_pi_apply v))

theorem quarticFinitePairCast_preimage_primitive :
    quarticFinitePairCast ⁻¹' quarticFinitePrimitiveBase K=
      Set.univ.pi (fun v=>localGoodPair v) := by
  have h (v : FinitePrime K) :
      quarticIntegralPairCast v ⁻¹' quarticLocalInvariantBase v 0=localGoodPair v := by
    rw [quarticIntegralPairCast_preimage_base]
    ext p
    have hz (x : LocalIntegers v) : x∈localResidueIdeal v 0 := (localResidueIdeal_iff _ _ _).2 (Or.inr (Nat.zero_le _))
    simp [quarticIntegralPairDepth,localGoodPair,localPrimitive,hz]
    tauto
  ext p
  simp only [Set.mem_preimage,quarticFinitePrimitiveBase,Set.mem_univ_pi,quarticFinitePairCast]
  exact forall_congr' (fun v=>Set.ext_iff.mp (h v) (p v))

theorem quarticFinitePairCast_map_primitive :
    Measure.map quarticFinitePairCast
      ((rawPairHaarLaw K).restrict (Set.univ.pi (fun v=>localGoodPair v)))=
        (quarticCompletedPairLaw K).restrict (quarticFinitePrimitiveBase K) := by
  let := finitePrime_countable (K:=K)
  have hB : MeasurableSet (quarticFinitePrimitiveBase K) :=
    MeasurableSet.univ_pi (fun v=>(quarticLocalInvariantBase_isOpen v 0).measurableSet)
  rw [←quarticFinitePairCast_preimage_primitive,←Measure.restrict_map quarticFinitePairCast_measurable hB]
  congr 1
  exact Measure.infinitePi_map_pi _ (fun v=>(quarticIntegralPairCast_continuous v).measurable)

theorem quarticContentDilationFactor_product (a : IntegralContent K) :
    (∏' v : FinitePrime K,ENNReal.ofReal ((primeNorm v^(10*(contentAt a v).toNat))⁻¹)) =
      ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹) := by
  let S := (eventually_cofinite.mp (contentAt_cofinite a)).toFinset
  have hz (v : FinitePrime K) (hv : v∉S) : contentAt a v=0 := by
    by_contra h
    exact hv ((eventually_cofinite.mp (contentAt_cofinite a)).mem_toFinset.mpr h)
  rw [tprod_eq_prod (s:=S) (fun v hv=>by simp [hz v hv]),←ENNReal.ofReal_prod_of_nonneg
    (fun v _=>inv_nonneg.mpr (pow_nonneg (primeNorm_pos v).le _)),integralContent_norm_orders,orderProduct_eq_prod _ S hz,
    Finset.prod_inv_distrib,←Finset.prod_pow]
  congr 2
  apply Finset.prod_congr rfl
  intro v _
  have he : primeNorm v^(contentAt a v).toNat=primeNorm v^contentAt a v := by
    rw [←zpow_natCast,Int.toNat_of_nonneg (contentAt_nonneg a v)]
  rw [Nat.mul_comm 10 _,pow_mul,he]

theorem quarticNormalizeFinitePair_map (a : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) :
    Measure.map (quarticNormalizeFinitePair a)
        ((quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a)) =
      ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹) •
        (quarticCompletedPairLaw K).restrict (quarticFinitePrimitiveBase K) := by
  let := finitePrime_countable (K:=K)
  let M (v : FinitePrime K) := quarticPairDilation v (localUniformizerPow v (contentAt a v).toNat)⁻¹
  let B (v : FinitePrime K) := quarticLocalInvariantBase v (contentAt a v).toNat
  let B₀ (v : FinitePrime K) := quarticLocalInvariantBase v 0
  let k (v : FinitePrime K) := ENNReal.ofReal ((primeNorm v^(10*(contentAt a v).toNat))⁻¹)
  let hμ := quarticCompletedPairLaw K
  let : IsFiniteMeasure hμ := by unfold hμ quarticCompletedPairLaw; infer_instance
  have hloc (v : FinitePrime K) : Measure.map (M v) ((quarticCompletedLocalPairLaw v).restrict (B v)) =
      k v • (quarticCompletedLocalPairLaw v).restrict (B₀ v) := by
    rw [quarticCompletedLocalPairLaw_restrict a v]
    rw [quarticCompletedLocalPairLaw,Measure.restrict_map (quarticIntegralPairCast_continuous v).measurable
      (quarticLocalInvariantBase_isOpen v 0).measurableSet, quarticIntegralPairCast_map_base]
    exact quarticLocalInvariantBase_dilation v hI _
  let : IsFiniteMeasure (Measure.map (quarticNormalizeFinitePair a)
    (hμ.restrict (quarticFiniteContentBase a))) := (hμ.restrict _).isFiniteMeasure_map _
  apply measure_eq_of_pi_boxes
  intro D hD
  have hbox (E : ∀ v : FinitePrime K, Set (Fin 2→LocalField v)) (hE : ∀ v,MeasurableSet (E v))
      (F : ∀ v : FinitePrime K,Set (Fin 2→LocalField v)) (hF : ∀ v,MeasurableSet (F v)) :
      (hμ.restrict (Set.univ.pi F)) (Set.univ.pi E)=
        ∏' v : FinitePrime K,quarticCompletedLocalPairLaw v (E v∩F v) := by
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hE),←Set.pi_inter_distrib]
    exact Measure.infinitePi_pi_univ _ (fun v=>(hE v).inter (hF v))
  have hmeas (v : FinitePrime K) : Measurable (M v) := (M v).continuous.measurable
  have h₁ (v : FinitePrime K) : MeasurableSet (B v) := (quarticLocalInvariantBase_isOpen v _).measurableSet
  have h₀ (v : FinitePrime K) : MeasurableSet (B₀ v) := (quarticLocalInvariantBase_isOpen v _).measurableSet
  have he : quarticNormalizeFinitePair a ⁻¹' Set.univ.pi D =
      Set.univ.pi (fun v=>M v ⁻¹' D v) := by rfl
  have hloc' (v : FinitePrime K) :
      quarticCompletedLocalPairLaw v (M v ⁻¹' D v∩B v)=
        k v * quarticCompletedLocalPairLaw v (D v∩B₀ v) := by
    have h := congrArg (fun ν : Measure (Fin 2→LocalField v)=>ν (D v)) (hloc v)
    simpa only [Measure.map_apply (hmeas v) (hD v),Measure.restrict_apply ((hD v).preimage (hmeas v)),
      Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hD v)] using h
  have hk (v : FinitePrime K) : k v≤1 := by
    rw [show k v=ENNReal.ofReal ((primeNorm v^(10*(contentAt a v).toNat))⁻¹) from rfl,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ (primeNorm_one_le v)))
  rw [Measure.map_apply (quarticNormalizeFinitePair_measurable a) (MeasurableSet.univ_pi hD),he,
    Measure.smul_apply,smul_eq_mul,show quarticFiniteContentBase a=Set.univ.pi B from rfl,
    show quarticFinitePrimitiveBase K=Set.univ.pi B₀ from rfl,
    hbox _ (fun v=>(hD v).preimage (hmeas v)) _ h₁,hbox _ hD _ h₀]
  simp_rw [hloc']
  rw [ennreal_tprod_mul_of_le_one _ _ hk (fun _=>MeasureTheory.prob_le_one)]
  rw [show (∏' v : FinitePrime K,k v)=_ from quarticContentDilationFactor_product a]

theorem quarticFiniteHaar_normalized_pushforward (a : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    Measure.map (quarticNormalizeFinitePair a ∘ quarticFinitePairMap)
        ((vectorLaw K 5).withDensity (fun x=>ENNReal.ofReal (quarticFullVectorWeight a x))) =
      (ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) *
        ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) •
        Measure.map quarticFinitePairCast
          ((rawPairHaarLaw K).restrict (Set.univ.pi (fun v=>localGoodPair v))) := by
  have hN := quarticNormalizeFinitePair_measurable a
  rw [←Measure.map_map hN quarticFinitePairMap_measurable,
    quarticFiniteHaar_pushforward a hI hM,Measure.map_smul _ hN.aemeasurable,
    quarticNormalizeFinitePair_map a hI,smul_smul,quarticFinitePairCast_map_primitive]

end SelmerRank
