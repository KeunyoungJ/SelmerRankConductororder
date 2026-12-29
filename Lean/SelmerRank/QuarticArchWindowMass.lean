import SelmerRank.QuarticArchChartProjection
import SelmerRank.QuarticUniformSection

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulAction WeierstrassCurve SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology

namespace SelmerRank.QuarticArchChart

section
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def nonsingular (p : Fin 2→F) := 4*(p 0)^3+27*(p 1)^2≠0

theorem nonsingular_iff (f : BinaryQuartic F) :
    f.nonsingular ↔ nonsingular (quarticNormalizedInvariantPair f) := by
  have he : f.discInvariant= -110592*(4*f.normalizedA^3+27*f.normalizedB^2) := by
    simp [BinaryQuartic.discInvariant,BinaryQuartic.normalizedA,BinaryQuartic.normalizedB]
    ring
  change f.discInvariant≠0 ↔ 4*f.normalizedA^3+27*f.normalizedB^2≠0
  rw [he,mul_ne_zero_iff]
  norm_num

theorem center_parameters (m : QuarticChartFamily F) (s : Fin 2→F) :
    quarticNormalizedInvariantPair (m.model (QuarticChartFamily.center s))=m.parameters s := by
  cases m with
  | trivial=>exact quarticTrivialChartSection_parameters _
  | pointY r=>exact quarticPointYChartSection_parameters r _
  | pointX=>exact quarticPointXChartSection_parameters _

def windowRegion (q : (Fin 2→F)→BinaryQuartic F) (H : Matrix (Fin 2) (Fin 2) F)
    (B : Set (Fin 2→F)) : Set (Fin 5→F) :=
  {z | ∃ p∈B,∃ g∈quarticArchWindowPlace F,((g • q p).transform H).coeffs=z}

theorem chart_value (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F)
    (x : QuarticChartAxis→F) :
    coeffs (m.chart G H x)=
      ((((m.model (QuarticChartFamily.center (x ∘ Sum.inr))).transform G).transform
        (quarticChartGroupPart x)).transform H).coeffs := by
  rw [coeffs,QuarticChartFamily.chart,quarticFullChartApply,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id,m.model_center,BinaryQuartic.transform_mul _ _ H]

theorem region_eq_windowRegion (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F)
    (q : (Fin 2→F)→BinaryQuartic F) (σ : (Fin 2→F)→Fin 2→F) (B : Set (Fin 2→F))
    (hq : ∀ p∈B,(m.model (QuarticChartFamily.center (σ p))).transform G=q p) :
    region m G H (σ '' B)=windowRegion q H B := by
  ext z
  constructor
  · rintro ⟨_,⟨x,⟨⟨u,hu,hux⟩,⟨p,hp,hpx⟩⟩,rfl⟩,rfl⟩
    refine ⟨p,hp,quarticArchWindowPoint ⟨u,hu⟩,⟨⟨u,hu⟩,rfl⟩,?_⟩
    have hm : quarticChartGroupPart x=mat (quarticArchWindowStandardCoordinates u) := by
      rw [hux]
      rfl
    rw [chart_value,←hpx,hq p hp,hm]
    exact congrArg (fun f : BinaryQuartic F=>(f.transform H).coeffs)
      (quarticArchWindowStandard_transform u hu (q p)).symm
  · rintro ⟨p,hp,_,⟨u,rfl⟩,rfl⟩
    let x : QuarticChartAxis→F := Sum.elim (quarticArchWindowStandardCoordinates u.val) (σ p)
    have hx : x∈quarticArchChartBox (σ '' B) := ⟨⟨u.val,u.property,rfl⟩,⟨p,hp,rfl⟩⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [chart_value,show x ∘ Sum.inr=σ p from rfl,hq p hp]
    exact congrArg (fun f : BinaryQuartic F=>(f.transform H).coeffs)
      (quarticArchWindowStandard_transform u.val u.property (q p))

variable [MeasurableSpace F] [BorelSpace F] [ProperSpace F]

theorem window_map (h2 : ‖(2:F)‖=2) (μ : Measure F) (d : ℕ) (h : Formula μ d)
    (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F)
    (hG : G.det≠0) (hH : H.det≠0)
    (q : (Fin 2→F)→BinaryQuartic F) (σ : (Fin 2→F)→Fin 2→F)
    {B : Set (Fin 2→F)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p)
    (hm : Measurable σ) (hi : ∀ p∈B,m.parameters (σ p)=p)
    (hq : ∀ p∈B,(m.model (QuarticChartFamily.center (σ p))).transform G=q p) :
    MeasurableSet (windowRegion q H B) ∧
    Measure.map pair ((vector μ 5).restrict (windowRegion q H B))=
      factor μ d • (vector μ 2).restrict B := by
  have hj : InjOn σ B := fun x hx y hy he=>
    (hi x hx).symm.trans ((congrArg m.parameters he).trans (hi y hy))
  have hk : InjOn m.parameters (σ '' B) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [hi x hx,hi y hy] at he
    exact congrArg σ he
  have hr : m.parameters '' (σ '' B)=B := by
    rw [Set.image_image]
    exact (Set.EqOn.image_eq hi).trans (Set.image_id _)
  have hns : ∀ s∈σ '' B,(m.model (QuarticChartFamily.center s)).nonsingular := by
    rintro _ ⟨p,hp,rfl⟩
    rw [nonsingular_iff,center_parameters,hi p hp]
    exact hn p hp
  have hs := hB.image_of_measurable_injOn hm hj
  rw [←region_eq_windowRegion m G H q σ B hq,h m G H hG hH _ hs hk hns,hr]
  refine ⟨?_,rfl⟩
  have hc : ContinuousOn (m.chart G H) (quarticArchChartBox (σ '' B)) :=
    fun x hx=>(m.analytic x G H hG hH (quarticArchChartBox_den _ x hx)).1.continuousAt.continuousWithinAt
  have hbox := (box_measurable hs).image_of_continuousOn_injOn hc
    (quarticArchChartBox_injOn h2 m G H hG hH _ hk hns)
  apply hbox.image_of_continuousOn_injOn coeffs_continuous.continuousOn
  intro x _ y _ hxy
  exact funext fun i=>by simpa [coeffs] using congrFun hxy (quarticChartAugmentIndex i)

def identityBranch (t : F) (p : Fin 2→F) := archTrivialSection (p 0) (p 1) t

theorem identity_map (h2 : ‖(2:F)‖=2) (μ : Measure F) (d : ℕ) (h : Formula μ d) (t : F) (ht : t≠0)
    (H : Matrix (Fin 2) (Fin 2) F) (hH : H.det≠0)
    {B : Set (Fin 2→F)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p) :
    MeasurableSet (windowRegion (identityBranch t) H B) ∧
    Measure.map pair ((vector μ 5).restrict (windowRegion (identityBranch t) H B))=
      factor μ d • (vector μ 2).restrict B := by
  apply window_map h2 μ d h .trivial (scaleGL t ht).val H (scaleGL t ht).det_ne_zero hH
    _ id hB hn measurable_id (fun _ _=>rfl)
  intro p _
  change (trivialQuartic (p 0) (p 1)).transform !![t,0;0,1]=_
  rw [BinaryQuartic.transform_diagonal _ t ht]
  apply BinaryQuartic.eq_of_coeff_eq <;>
    simp [identityBranch,archTrivialSection,trivialQuartic,BinaryQuartic.scaleCoeffs] <;> field_simp

end

def lowParam (p : Fin 2→ℝ) : Fin 2→ℝ := ![p 0,archLeast (p 0) (p 1)]

theorem lowParam_measurable : Measurable lowParam := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_archLeast.comp (f:=fun p : Fin 2→ℝ=>(p 0,p 1)) (by fun_prop)

theorem lowParam_inverse (p : Fin 2→ℝ) (hp : threeReal (p 0) (p 1)) :
    QuarticChartFamily.pointX.parameters (lowParam p)=p := by
  funext i
  fin_cases i
  · rfl
  · change -(archLeast (p 0) (p 1))^3-p 0*archLeast (p 0) (p 1)=p 1
    linear_combination -(archLeast_graph hp).1

def realBranch (t : ℝ) (b : Bool) (p : Fin 2→ℝ) := archRealSection (p 0) (p 1) t b

theorem real_map (μ : Measure ℝ) [μ.IsAddHaarMeasure] (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det≠0) (b : Bool)
    {B : Set (Fin 2→ℝ)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p)
    (hb : ∀ p∈B,archRealAllowed (p 0) (p 1) b) :
    MeasurableSet (windowRegion (realBranch t b) H B) ∧
    Measure.map pair ((vector μ 5).restrict (windowRegion (realBranch t b) H B))=
      factor μ 1 • (vector μ 2).restrict B := by
  cases b
  · exact identity_map (by norm_num) μ 1 (real_formula μ) t ht.ne' H hH hB hn
  · let g := scaleGL (Real.sqrt t) (Real.sqrt_pos.mpr ht).ne'
    apply window_map (by norm_num) μ 1 (real_formula μ) .pointX g.val H g.det_ne_zero hH _
      lowParam hB hn lowParam_measurable (fun p hp=>lowParam_inverse p (hb p hp rfl))
    intro p _
    change (pointQuartic (p 0) (archLeast (p 0) (p 1)) 0).transform !![Real.sqrt t,0;0,1]=_
    rw [BinaryQuartic.transform_diagonal _ _ (Real.sqrt_pos.mpr ht).ne',Real.sq_sqrt ht.le]
    apply BinaryQuartic.eq_of_coeff_eq <;>
      simp [realBranch,archRealSection,pointQuartic,BinaryQuartic.scaleCoeffs] <;> field_simp

theorem complex_map (μ : Measure ℂ) [μ.IsAddHaarMeasure] (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.det≠0)
    {B : Set (Fin 2→ℂ)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p) :
    MeasurableSet (windowRegion (fun p=>archComplexSection (p 0) (p 1) t) H B) ∧
    Measure.map pair ((vector μ 5).restrict
      (windowRegion (fun p=>archComplexSection (p 0) (p 1) t) H B))=
      factor μ 2 • (vector μ 2).restrict B :=
  identity_map Complex.norm_two μ 2 (complex_formula μ) t (by exact_mod_cast ht.ne') H hH hB hn



section
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def stabilizerWeight (z : Fin 5→F) : ℝ≥0∞ :=
  (Nat.card (stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (BinaryQuartic.ofCoeffs z)):ℝ≥0∞)⁻¹

def shortCurve (p : Fin 2→F) : WeierstrassCurve F := ⟨0,0,0,p 0,p 1⟩

instance (p : Fin 2→F) : (shortCurve p).IsShortNF := ⟨rfl,rfl,rfl⟩

theorem shortCurve_elliptic (p : Fin 2→F) (hp : nonsingular p) : (shortCurve p).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero,Δ_of_isShortNF]
  exact mul_ne_zero (by norm_num) hp

theorem window_fiber {q : (Fin 2→F)→BinaryQuartic F} {H : Matrix (Fin 2) (Fin 2) F}
    (hH : H.det≠0) {B : Set (Fin 2→F)}
    (hq : ∀ p∈B,∃ f : SolubleFiber (shortCurve p),f.val.val=q p)
    {z : Fin 5→F} (hz : z∈windowRegion q H B) :
    ∃ p∈B,pair z=p ∧ ∃ f : SolubleFiber (shortCurve p),f.val.val=BinaryQuartic.ofCoeffs z := by
  obtain ⟨p,hp,_,⟨u,rfl⟩,rfl⟩ := hz
  obtain ⟨f,hf⟩ := hq p hp
  rw [←hf,quarticArchWindowPoint,quarticProjective_smul_mk,BinaryQuartic.transform_mul,
    pair,BinaryQuartic.ofCoeffs_coeffs]
  let M := quarticArchWindowGL u * GeneralLinearGroup.mkOfDetNeZero H hH
  have hi := f.val.val.normalized_transform M.val M.det_ne_zero
  have ha : (f.val.val.transform M.val).normalizedA=p 0 := hi.1.trans f.val.property.1
  have hb : (f.val.val.transform M.val).normalizedB=p 1 := hi.2.1.trans f.val.property.2.1
  refine ⟨p,hp,?_,⟨⟨f.val.val.transform M.val,ha,hb,hi.2.2.mpr f.val.property.2.2⟩,
    (quarticLocalSoluble_transform_iff _ M).mpr f.property⟩,rfl⟩
  funext i
  fin_cases i
  · exact ha
  · exact hb

variable [MeasurableSpace F]

def weightedProjection (μ : Measure F) (T : Set (Fin 5→F)) : Measure (Fin 2→F) :=
  Measure.map pair (((vector μ 5).restrict T).withDensity stabilizerWeight)

theorem weightedProjection_eq [BorelSpace F] [ProperSpace F] (μ : Measure F)
    {T : Set (Fin 5→F)} (hT : MeasurableSet T) (w : (Fin 2→F)→ℝ≥0∞)
    (hm : Measurable w) (hw : ∀ z∈T,stabilizerWeight z=w (pair z)) :
    weightedProjection μ T=(Measure.map pair ((vector μ 5).restrict T)).withDensity w := by
  have he : stabilizerWeight=ᵐ[(vector μ 5).restrict T]w ∘ pair :=
    (ae_restrict_mem hT).mono (fun z hz=>hw z hz)
  rw [weightedProjection,withDensity_congr_ae he,density_map _ _ pair_continuous.measurable _ hm]

end

def threeRoots : Set (Fin 2→ℝ) := {p | threeReal (p 0) (p 1)}

theorem threeRoots_open : IsOpen threeRoots :=
  isOpen_lt (by fun_prop : Continuous (fun p : Fin 2→ℝ=>4*(p 0)^3+27*(p 1)^2)) continuous_const

def realReciprocal (p : Fin 2→ℝ) : ℝ≥0∞ :=
  (archRealStabSize (p 0) (p 1):ℝ≥0∞)⁻¹

theorem realReciprocal_measurable : Measurable realReciprocal := by
  have he : realReciprocal=threeRoots.piecewise (fun _=>(4:ℝ≥0∞)⁻¹) (fun _=>(2:ℝ≥0∞)⁻¹) := by
    funext p
    by_cases h : threeReal (p 0) (p 1) <;>
      simp [realReciprocal,archRealStabSize,threeRoots,Set.piecewise,h]
  rw [he]
  exact measurable_const.piecewise threeRoots_open.measurableSet measurable_const

theorem nat_reciprocal (n : ℕ) (hn : 0<n) : (n:ℝ≥0∞)⁻¹=ENNReal.ofReal (1/(n:ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn),ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

theorem real_reciprocal_total :
    realReciprocal + threeRoots.indicator realReciprocal=(fun _=>ENNReal.ofReal (1/2)) := by
  funext p
  rw [Pi.add_apply]
  by_cases hp : p∈threeRoots
  · rw [Set.indicator_of_mem hp,realReciprocal,archRealStabSize,
      ite_eq_left (show threeReal (p 0) (p 1) from hp),nat_reciprocal 4 (by decide),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  · rw [Set.indicator_of_notMem hp,realReciprocal,archRealStabSize,
      ite_eq_right (show ¬threeReal (p 0) (p 1) from hp),nat_reciprocal 2 (by decide)]
    norm_num

theorem real_weighted_map (μ : Measure ℝ) [μ.IsAddHaarMeasure] (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det≠0) (b : Bool)
    {B : Set (Fin 2→ℝ)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p)
    (hb : ∀ p∈B,archRealAllowed (p 0) (p 1) b) :
    weightedProjection μ (windowRegion (realBranch t b) H B)=
      factor μ 1 • ((vector μ 2).restrict B).withDensity realReciprocal := by
  obtain ⟨hm,he⟩ := real_map μ t ht H hH b hB hn hb
  rw [weightedProjection_eq μ hm realReciprocal realReciprocal_measurable _,he,withDensity_smul_measure]
  intro z hz
  have hq (p : Fin 2→ℝ) (hp : p∈B) :
      ∃ f : SolubleFiber (shortCurve p),f.val.val=realBranch t b p := by
    let : (shortCurve p).IsElliptic := shortCurve_elliptic p (hn p hp)
    exact ⟨archRealFiber (shortCurve p) t ht ⟨b,hb p hp⟩,
      archRealFiber_val (shortCurve p) t ht ⟨b,hb p hp⟩⟩
  obtain ⟨p,hp,hz',f,hf⟩ := window_fiber hH hq hz
  let : (shortCurve p).IsElliptic := shortCurve_elliptic p (hn p hp)
  rw [stabilizerWeight,←hf,archRealStabSize_eq (shortCurve p) f,hz']
  rfl

theorem real_weighted_total (μ : Measure ℝ) [μ.IsAddHaarMeasure] (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det≠0)
    {B : Set (Fin 2→ℝ)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p) :
    weightedProjection μ (windowRegion (realBranch t false) H B)+
      weightedProjection μ (windowRegion (realBranch t true) H (threeRoots ∩ B))=
      (factor μ 1 * ENNReal.ofReal (1/2)) • (vector μ 2).restrict B := by
  have hm := threeRoots_open.measurableSet
  rw [real_weighted_map μ t ht H hH false hB hn (fun _ _=>by simp [archRealAllowed]),
    real_weighted_map μ t ht H hH true (hm.inter hB) (fun p hp=>hn p hp.2)
      (fun _ hp _=>hp.1),←smul_add,←Measure.restrict_restrict hm,←withDensity_indicator hm,
    ←withDensity_add_left realReciprocal_measurable,real_reciprocal_total,withDensity_const,mul_smul]

theorem complex_weighted_total (μ : Measure ℂ) [μ.IsAddHaarMeasure] (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.det≠0)
    {B : Set (Fin 2→ℂ)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p) :
    weightedProjection μ (windowRegion (fun p=>archComplexSection (p 0) (p 1) t) H B)=
      (factor μ 2 * ENNReal.ofReal (1/4)) • (vector μ 2).restrict B := by
  obtain ⟨hm,he⟩ := complex_map μ t ht H hH hB hn
  rw [weightedProjection_eq μ hm (fun _=>ENNReal.ofReal (1/4)) measurable_const _,he,
    withDensity_smul_measure,withDensity_const,mul_smul]
  intro z hz
  have hq (p : Fin 2→ℂ) (hp : p∈B) :
      ∃ f : SolubleFiber (shortCurve p),f.val.val=archComplexSection (p 0) (p 1) t := by
    let : (shortCurve p).IsElliptic := shortCurve_elliptic p (hn p hp)
    obtain ⟨f,hf,_⟩ := archComplexSection_spec (shortCurve p) t ht
    exact ⟨f,hf⟩
  obtain ⟨p,hp,_,f,hf⟩ := window_fiber hH hq hz
  let : (shortCurve p).IsElliptic := shortCurve_elliptic p (hn p hp)
  rw [stabilizerWeight,←hf,archComplexStabSize_eq (shortCurve p) f,nat_reciprocal 4 (by decide)]
  norm_num



theorem real_window_orbit (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det≠0) (b : Bool)
    {B : Set (Fin 2→ℝ)} (hn : ∀ p∈B,nonsingular p)
    (hb : ∀ p∈B,archRealAllowed (p 0) (p 1) b) (z : Fin 5→ℝ)
    (hz : z∈windowRegion (realBranch t b) H B) :
    pair z∈B ∧ ∃ M : GL (Fin 2) ℝ,
      (realBranch t b (pair z)).transform M.val=BinaryQuartic.ofCoeffs z := by
  obtain ⟨p,hp,_,⟨u,rfl⟩,he⟩ := hz
  let M := quarticArchWindowGL u * GeneralLinearGroup.mkOfDetNeZero H hH
  rw [quarticArchWindowPoint,quarticProjective_smul_mk,BinaryQuartic.transform_mul] at he
  have hq : (realBranch t b p).transform M.val=BinaryQuartic.ofCoeffs z :=
    (BinaryQuartic.ofCoeffs_coeffs _).symm.trans (congrArg BinaryQuartic.ofCoeffs he)
  let : (shortCurve p).IsElliptic := shortCurve_elliptic p (hn p hp)
  let f := archRealFiber (shortCurve p) t ht ⟨b,hb p hp⟩
  have hf : f.val.val=realBranch t b p := archRealFiber_val (shortCurve p) t ht ⟨b,hb p hp⟩
  have hpz : pair z=p := by
    rw [pair,←hq,quarticNormalizedInvariantPair_transform _ _ M.det_ne_zero,←hf]
    funext i
    fin_cases i
    · exact f.val.property.1
    · exact f.val.property.2.1
  rw [hpz]
  exact ⟨hp,M,hq⟩

theorem real_window_disjoint (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det≠0)
    {B : Set (Fin 2→ℝ)} (hn : ∀ p∈B,nonsingular p) :
    Disjoint (windowRegion (realBranch t false) H B)
      (windowRegion (realBranch t true) H (threeRoots ∩ B)) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  obtain ⟨hp,g,hg⟩ := real_window_orbit t ht H hH false hn (fun _ _=>by simp [archRealAllowed]) z hx
  obtain ⟨hq,k,hk⟩ := real_window_orbit t ht H hH true
    (B:=threeRoots ∩ B) (fun p hp=>hn p hp.2) (fun _ hy _=>hy.1) z hy
  let W := shortCurve (pair z)
  let : W.IsElliptic := shortCurve_elliptic _ (hn _ hp)
  let b₀ : {b : Bool // archRealAllowed W.a₄ W.a₆ b} := ⟨false,by simp [archRealAllowed]⟩
  let b₁ : {b : Bool // archRealAllowed W.a₄ W.a₆ b} := ⟨true,fun _=>hq.1⟩
  have he : b₀=b₁ := by
    apply (archRealFiber_bijective W t ht).injective
    apply Quotient.sound
    refine ⟨g*k⁻¹,?_⟩
    rw [archRealFiber_val,archRealFiber_val]
    change (realBranch t false (pair z)).transform (g.val * (k⁻¹).val)=realBranch t true (pair z)
    rw [←BinaryQuartic.transform_mul,hg,←hk,BinaryQuartic.transform_mul,
      show k.val * (k⁻¹).val=1 from k.val_inv,
      BinaryQuartic.transform_one]
  exact Bool.false_ne_true (congrArg Subtype.val he)

def realWindow (t : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (B : Set (Fin 2→ℝ)) : Set (Fin 5→ℝ) :=
  windowRegion (realBranch t false) H B ∪ windowRegion (realBranch t true) H (threeRoots ∩ B)

theorem real_window_total (μ : Measure ℝ) [μ.IsAddHaarMeasure] (t : ℝ) (ht : 0<t)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det≠0)
    {B : Set (Fin 2→ℝ)} (hB : MeasurableSet B) (hn : ∀ p∈B,nonsingular p) :
    MeasurableSet (realWindow t H B) ∧
    weightedProjection μ (realWindow t H B)=
      (factor μ 1 * ENNReal.ofReal (1/2)) • (vector μ 2).restrict B := by
  have hm := (real_map μ t ht H hH false hB hn (fun _ _=>by simp [archRealAllowed])).1
  have hm' := (real_map μ t ht H hH true (threeRoots_open.measurableSet.inter hB)
    (fun p hp=>hn p hp.2) (fun _ hp _=>hp.1)).1
  refine ⟨hm.union hm',?_⟩
  rw [←real_weighted_total μ t ht H hH hB hn]
  unfold weightedProjection realWindow
  rw [Measure.restrict_union (real_window_disjoint t ht H hH hn) hm',withDensity_add_measure,
    Measure.map_add _ _ pair_continuous.measurable]

end SelmerRank.QuarticArchChart
