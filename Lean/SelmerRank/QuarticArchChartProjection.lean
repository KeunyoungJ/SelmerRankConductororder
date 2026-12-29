import SelmerRank.QuarticArchWindowCharts
import SelmerRank.QuarticPGLChartHaar
import SelmerRank.QuarticLocalChartMeasureFormula

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter SelmerRank.QuarticPGLChart
open scoped Classical ENNReal MatrixGroups Topology

namespace SelmerRank.QuarticArchChart

section
variable {F : Type} [NontriviallyNormedField F]

def coeffs (x : QuarticChartAxis→F) : Fin 5→F := x ∘ quarticChartAugmentIndex.symm

def pair (z : Fin 5→F) : Fin 2→F := quarticNormalizedInvariantPair (BinaryQuartic.ofCoeffs z)

def region (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F)
    (S : Set (Fin 2→F)) : Set (Fin 5→F) :=
  coeffs '' (m.chart G H '' quarticArchChartBox S)

theorem parameter_continuous (m : QuarticChartFamily F) : Continuous m.parameters :=
  continuous_iff_continuousAt.mpr (fun s=>(m.parameter_derivative s).choose_spec.1.continuousAt)

theorem jac_continuous (m : QuarticChartFamily F) : Continuous m.jac := by
  cases m <;> unfold QuarticChartFamily.jac <;> fun_prop

theorem pair_continuous : Continuous (pair (F:=F)) := quarticVectorPair_continuous_generic

theorem coeffs_continuous : Continuous (coeffs (F:=F)) := by unfold coeffs;fun_prop

variable [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
variable (μ : Measure F) [μ.IsAddHaarMeasure]

omit [BorelSpace F] [ProperSpace F] in
def vector (μ : Measure F) (n : ℕ) := Measure.pi (fun _ : Fin n=>μ)

omit [BorelSpace F] [ProperSpace F] in
def axes (μ : Measure F) := Measure.pi (fun _ : QuarticChartAxis=>μ)

instance vector_isAddHaar (n : ℕ) : (vector μ n).IsAddHaarMeasure := by
  unfold vector
  infer_instance

instance axes_isAddHaar : (axes μ).IsAddHaarMeasure := by
  unfold axes
  infer_instance

omit [BorelSpace F] in
theorem coeffs_mass (T : Set (QuarticChartAxis→F)) :
    vector μ 5 (coeffs '' T)=axes μ T := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 5=>F) quarticChartAugmentIndex
  have he : MeasurePreserving e (axes μ) (vector μ 5) :=
    measurePreserving_piCongrLeft (fun _ : Fin 5=>μ) quarticChartAugmentIndex
  have hf : coeffs=e := by
    funext x i
    obtain ⟨j,rfl⟩ := quarticChartAugmentIndex.surjective i
    simp [coeffs,e,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hf,←he.measure_preimage_emb e.measurableEmbedding,Set.preimage_image_eq _ e.injective]

theorem box_measurable {S : Set (Fin 2→F)} (hS : MeasurableSet S) :
    MeasurableSet (quarticArchChartBox S) :=
  (quarticArchStandardWindow_compact.isClosed.measurableSet.prod hS).preimage
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : QuarticChartAxis=>F)).measurable

def parameterDensity (m : QuarticChartFamily F) (d : ℕ) (s : Fin 2→F) :=
  ENNReal.ofReal (‖m.jac s‖^d)

theorem parameterDensity_measurable (m : QuarticChartFamily F) (d : ℕ) :
    Measurable (parameterDensity m d) :=
  ((jac_continuous m).norm.pow d).measurable.ennreal_ofReal

def jacobian (m : QuarticChartFamily F) (d : ℕ) (x : QuarticChartAxis→F) :=
  ENNReal.ofReal ((3072:ℝ)^d) * (density d (x ∘ Sum.inl) * parameterDensity m d (x ∘ Sum.inr))

def factor (μ : Measure F) (d : ℕ) :=
  ENNReal.ofReal ((3072:ℝ)^d) * weight μ d (quarticArchStandardWindow F)

theorem box_integral (m : QuarticChartFamily F) (d : ℕ)
    {S : Set (Fin 2→F)} (hS : MeasurableSet S) :
    (∫⁻ x in quarticArchChartBox S,jacobian m d x ∂axes μ)=
      factor μ d * ∫⁻ s in S,parameterDensity m d s ∂vector μ 2 := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : QuarticChartAxis=>F)
  have he : MeasurePreserving e (axes μ) ((vector μ 3).prod (vector μ 2)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : QuarticChartAxis=>μ)
  let J (z : (Fin 3→F) × (Fin 2→F)) := density d z.1 * parameterDensity m d z.2
  have hJ : Measurable J :=
    ((density_measurable d).comp measurable_fst).mul
      ((parameterDensity_measurable m d).comp measurable_snd)
  have hW := (quarticArchStandardWindow_compact (F:=F)).isClosed.measurableSet
  have h := setLIntegral_map (μ:=axes μ) (hW.prod hS) hJ he.measurable
  rw [he.map_eq,←Measure.prod_restrict] at h
  change (∫⁻ z,J z ∂((vector μ 3).restrict (quarticArchStandardWindow F)).prod ((vector μ 2).restrict S))=
    (∫⁻ x in quarticArchChartBox S,J (e x) ∂axes μ) at h
  change (∫⁻ x in quarticArchChartBox S,ENNReal.ofReal ((3072:ℝ)^d) * J (e x) ∂axes μ)=_
  have hm : Measurable (fun x=>J (e x)) := hJ.comp e.measurable
  rw [lintegral_const_mul _ hm,←h,factor,weight,withDensity_apply _ hW,
    mul_assoc]
  exact congrArg (_ * ·) (lintegral_prod_mul
    (μ:=(vector μ 3).restrict (quarticArchStandardWindow F)) (ν:=(vector μ 2).restrict S)
    (density_measurable d).aemeasurable (parameterDensity_measurable m d).aemeasurable)

end


theorem mass_of_jacobian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E→E} {T : Set E}
    (hT : MeasurableSet T) (hi : InjOn f T) (J : E→ℝ≥0∞)
    (h : ∀ x∈T,∃ L : E→L[ℝ]E,HasFDerivAt f L x ∧
      ENNReal.ofReal |L.det|=J x) :
    μ (f '' T)=∫⁻ x in T,J x ∂μ := by
  choose L hL he using h
  let D (x : E) := if hx : x∈T then L x hx else 0
  have hD (x : E) (hx : x∈T) : HasFDerivWithinAt f (D x) T x := by
    simpa [D,hx] using (hL x hx).hasFDerivWithinAt (s:=T)
  rw [←lintegral_abs_det_fderiv_eq_addHaar_image μ hT hD hi]
  apply setLIntegral_congr_fun hT
  intro x hx
  simp only [D,dite_eq_left hx,he x hx]

section
variable {F : Type} [NontriviallyNormedField F] [CharZero F]
variable (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F)
    (hG : G.det≠0) (hH : H.det≠0)

include hG hH in
theorem region_slice (S : Set (Fin 2→F)) (A : Set (Fin 2→F)) :
    region m G H S ∩ pair ⁻¹' A=region m G H (S ∩ m.parameters ⁻¹' A) := by
  have he (x : QuarticChartAxis→F) (hx : x∈quarticArchChartBox S) :
      pair (coeffs (m.chart G H x))=m.parameters (x ∘ Sum.inr) :=
    m.invariants x G H hG hH (quarticArchChartBox_den S x hx)
  ext y
  constructor
  · rintro ⟨⟨z,⟨x,hx,rfl⟩,rfl⟩,ha⟩
    exact ⟨_,⟨x,⟨hx.1,hx.2,by rwa [Set.mem_preimage,←he x hx]⟩,rfl⟩,rfl⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    have hx' : x∈quarticArchChartBox S := ⟨hx.1,hx.2.1⟩
    exact ⟨⟨_,⟨x,hx',rfl⟩,rfl⟩,by rw [Set.mem_preimage,he x hx'];exact hx.2.2⟩

omit [CharZero F] in
include hG hH in
theorem compact_region [ProperSpace F] (S : Set (Fin 2→F)) (hS : IsCompact S) :
    IsCompact (region m G H S) := by
  apply IsCompact.image _ coeffs_continuous
  exact (quarticArchChartBox_compact S hS).image_of_continuousOn fun x hx=>
    (m.analytic x G H hG hH (quarticArchChartBox_den S x hx)).1.continuousAt.continuousWithinAt

variable [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
variable (μ : Measure F) [μ.IsAddHaarMeasure] (d : ℕ)

def Formula (μ : Measure F) (d : ℕ) : Prop :=
  ∀ (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F),
    G.det≠0 → H.det≠0 → ∀ (S : Set (Fin 2→F)),MeasurableSet S →
    InjOn m.parameters S → (∀ s∈S,(m.model (QuarticChartFamily.center s)).nonsingular) →
    Measure.map pair ((vector μ 5).restrict (region m G H S))=
      factor μ d • (vector μ 2).restrict (m.parameters '' S)

variable [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]

theorem formula_of_jacobians (h2 : ‖(2:F)‖=2)
    (hp : ∀ (m : QuarticChartFamily F) (s : Fin 2→F),
      ∃ L : (Fin 2→F)→L[ℝ](Fin 2→F), HasFDerivAt m.parameters L s ∧
        ENNReal.ofReal |L.det|=parameterDensity m d s)
    (hc : ∀ (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F),
      G.det≠0 → H.det≠0 → ∀ (x : QuarticChartAxis→F),quarticChartDen x≠0 →
      ∃ L : (QuarticChartAxis→F)→L[ℝ](QuarticChartAxis→F),HasFDerivAt (m.chart G H) L x ∧
        ENNReal.ofReal |L.det|=jacobian m d x) :
    Formula μ d := by
  intro m G H hG hH S hS hi hns
  ext A hA
  let T := S ∩ m.parameters ⁻¹' A
  have hm : MeasurableSet T := hS.inter (hA.preimage (parameter_continuous m).measurable)
  have hi' := hi.mono (show T⊆S from Set.inter_subset_left)
  have hci := quarticArchChartBox_injOn h2 m G H hG hH T hi' (fun s hs=>hns s hs.1)
  have hπ := (pair_continuous (F:=F)).measurable
  rw [Measure.map_apply hπ hA,Measure.restrict_apply (hA.preimage hπ),Set.inter_comm,
    region_slice m G H hG hH,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,
    Set.inter_comm A,←Set.image_inter_preimage]
  change vector μ 5 (region m G H T)=factor μ d * vector μ 2 (m.parameters '' T)
  rw [region,coeffs_mass,mass_of_jacobian _ (box_measurable hm) hci (jacobian m d)
    (fun x hx=>hc m G H hG hH x (quarticArchChartBox_den T x hx)),box_integral μ m d hm,
    mass_of_jacobian _ hm hi' (parameterDensity m d) (fun s _=>hp m s)]

end

theorem real_formula (μ : Measure ℝ) [μ.IsAddHaarMeasure] : Formula μ 1 := by
  apply formula_of_jacobians μ 1 (by norm_num)
  · intro m s
    obtain ⟨L,hL,he⟩ := m.parameter_derivative s
    exact ⟨L,hL.hasFDerivAt,by simp [he,parameterDensity,Real.norm_eq_abs]⟩
  · intro m G H hG hH x hx
    obtain ⟨L,hL,he⟩ := quarticRealChart_jacobian m x G H hG hH hx
    refine ⟨L,hL,?_⟩
    rw [he,jacobian,density,parameterDensity,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    simp only [pow_one,mul_one,mul_assoc]
    rfl

theorem complex_formula (μ : Measure ℂ) [μ.IsAddHaarMeasure] : Formula μ 2 := by
  apply formula_of_jacobians μ 2 Complex.norm_two
  · intro m s
    obtain ⟨L,hL,he⟩ := m.parameter_derivative s
    refine ⟨L.restrictScalars ℝ,hL.hasFDerivAt.restrictScalars ℝ,?_⟩
    rw [complexContinuousLinearMap_realDet,abs_of_nonneg (sq_nonneg _),he,parameterDensity]
  · intro m G H hG hH x hx
    obtain ⟨L,hL,he⟩ := quarticComplexChart_realJacobian m x G H hG hH hx
    refine ⟨L,hL,?_⟩
    rw [he,jacobian,density,parameterDensity,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),mul_assoc]
    rfl

end SelmerRank.QuarticArchChart
