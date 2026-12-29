import SelmerRank.HigherLocalPush

/-! A product density on the local invariant pairs gives an upper
measure on the prescribed content. The Jacobian factors need not
be at most one individually. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherLocalComparison
open HigherWeilLocalFactor HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

theorem factor_hasProd (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0) :
    HasProd (fun v : FinitePrime K => ENNReal.ofReal (HigherWeilLocalFactor.finite J r v))
      (ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v)) := by
  have hf : Multipliable (fun v : FinitePrime K => ‖(scalar J r:LocalField v)‖) :=
    multipliable_of_hasFiniteMulSupport (scalar_finite K (scalar_ne hJ hr))
  have hg := (representationGoodFactor_product (K:=K) r).1.multipliable
  have h : Multipliable (fun v : FinitePrime K => HigherWeilLocalFactor.finite J r v) := hf.mul hg
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h.hasProd).congr (fun s => ?_)
  exact ENNReal.ofReal_prod_of_nonneg (fun v _ => (finite_pos hJ hr v).le)

theorem factor_mul {ι : Type} (k m : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (hc : c ≠ ⊤) (hk : HasProd k c) (hm : ∀ i, m i ≤ 1) :
    (∏' i, k i * m i) = c * ∏' i, m i := by
  have ht : (∏' i, m i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tprod_le_one hm)
  have h := ENNReal.Tendsto.mul hk (Or.inr ht) (ENNReal.multipliable_of_le_one hm).hasProd (Or.inr hc)
  exact HasProd.tprod_eq (h.congr (fun s => (Finset.prod_mul_distrib (s:=s)).symm))

variable {d : ℕ}
    (p : ∀ v : FinitePrime K, (Fin d → LocalIntegers v) → Fin 2 → LocalField v)
    (w : ∀ v : FinitePrime K, (Fin d → LocalIntegers v) → ℝ≥0∞)

def pairMap (x : AdelicVectors K d) : QuarticFinitePairSpace K := fun v => p v (x v)

theorem product_push (hp : ∀ v, Measurable (p v)) (hw : ∀ v, Measurable (w v))
    (hw' : ∀ v x, w v x ≤ 1) (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0)
    (g : ∀ v : FinitePrime K, (Fin 2 → LocalField v) → ℝ≥0∞)
    (hg : ∀ v, Measurable (g v)) (hg' : ∀ v z, g v z ≤ 1)
    (h : ∀ v, Measure.map (p v) ((localVectorHaar v d).withDensity (w v)) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) • (quarticCompletedLocalPairLaw v).withDensity (g v)) :
    Measure.map (pairMap p) ((vectorLaw K d).withDensity (infiniteProductDensity w)) =
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) •
        (quarticCompletedPairLaw K).withDensity (infiniteProductDensity g) := by
  let := finitePrime_countable (K:=K)
  let μ := (vectorLaw K d).withDensity (infiniteProductDensity w)
  have hμ : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    have h₁ : (∫⁻ x, infiniteProductDensity w x ∂vectorLaw K d) ≤ 1 :=
      (lintegral_mono (fun x => infiniteProductDensity_le_one _ x)).trans_eq (by simp [vectorLaw])
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h₁
  let : IsFiniteMeasure (Measure.map (pairMap p) μ) := μ.isFiniteMeasure_map _
  apply measure_eq_of_pi_boxes
  intro D hD
  let B (v : FinitePrime K) := p v ⁻¹' D v
  have hB (v) := (hD v).preimage (hp v)
  have hm : Measurable (pairMap p) :=
    Measurable.of_eval fun v => (hp v).comp (measurable_pi_apply v)
  have he : pairMap p ⁻¹' (Set.univ.pi D) = Set.univ.pi B := by ext; rfl
  have hloc (v : FinitePrime K) :
      (∫⁻ x in B v, w v x ∂localVectorHaar v d) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) * ∫⁻ z in D v, g v z ∂quarticCompletedLocalPairLaw v := by
    have e := congrArg (fun ν : Measure (Fin 2 → LocalField v) => ν (D v)) (h v)
    rw [Measure.map_apply (hp v) (hD v),withDensity_apply _ (hB v),Measure.smul_apply,
      smul_eq_mul,withDensity_apply _ (hD v)] at e
    exact e
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hD),he,withDensity_apply _ (MeasurableSet.univ_pi hB),
    Measure.smul_apply,smul_eq_mul,withDensity_apply _ (MeasurableSet.univ_pi hD),
    vectorLaw,quarticCompletedPairLaw,setLIntegral_infiniteProductDensity _ _ _ hw hw' hB,
    setLIntegral_infiniteProductDensity _ _ _ hg hg' hD]
  change (∏' v, ∫⁻ x in B v, w v x ∂localVectorHaar v d) = _
  simp_rw [hloc]
  exact factor_mul _ _ _ ENNReal.ofReal_ne_top (factor_hasProd J r hJ hr) (fun v =>
    (setLIntegral_le_lintegral _ _).trans ((lintegral_mono (hg' v)).trans_eq (by simp)))


theorem product_upper (hp : ∀ v, Measurable (p v)) (hw : ∀ v, Measurable (w v))
    (hw' : ∀ v x, w v x ≤ 1) (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0)
    (a : IntegralContent K)
    (h : ∀ v, ∃ g : (Fin 2 → LocalField v) → ℝ≥0∞, Measurable g ∧ (∀ z, g z ≤ 1) ∧
      (∀ z ∉ quarticLocalInvariantBase v (contentAt a v).toNat, g z = 0) ∧
      Measure.map (p v) ((localVectorHaar v d).withDensity (w v)) =
        ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) • (localFieldVectorHaar v 2).withDensity g) :
    Measure.map (pairMap p) ((vectorLaw K d).withDensity (infiniteProductDensity w)) ≤
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a) := by
  let := finitePrime_countable (K:=K)
  choose g hg hg' hz he using h
  have ht (v) := (he v).trans (congrArg (fun m : Measure (Fin 2 → LocalField v) =>
    ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) • m) (pair_density v a (g v) (hz v)))
  rw [product_push p w hp hw hw' J r hJ hr g hg hg' ht]
  let B (v : FinitePrime K) := quarticLocalInvariantBase v (contentAt a v).toNat
  have hB : MeasurableSet (Set.univ.pi B) :=
    MeasurableSet.univ_pi (fun v => (quarticLocalInvariantBase_isOpen v _).measurableSet)
  have h₁ : (Set.univ.pi B).indicator (infiniteProductDensity g) = infiniteProductDensity g := by
    funext x
    rw [infiniteProductDensity_indicator]
    congr 1
    funext v z
    by_cases hz' : z ∈ B v
    · exact indicator_of_mem hz' _
    · exact (indicator_of_notMem hz' _).trans (hz v z hz').symm
  rw [←h₁,withDensity_indicator hB]
  have hm := withDensity_mono (μ:=(quarticCompletedPairLaw K).restrict (Set.univ.pi B))
    (g:=1) (Filter.Eventually.of_forall (fun x => infiniteProductDensity_le_one g x))
  rw [withDensity_one] at hm
  intro A
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hm A) zero_le

end SelmerRank.HigherLocalComparison
