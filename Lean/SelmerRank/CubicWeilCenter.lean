import SelmerRank.CubicWeilArch

/-!
The GL₂ and GL₃ determinant gauges in scalar and projective coordinates.
The scalar z is the final diagonal entry. Its measure is dz / |z|_v,
using ordinary plane area at a complex place. The chart in dimension
eight subtracts one from each of the first two diagonal entries.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace
open scoped Classical ENNReal MatrixGroups Topology NumberField

namespace SelmerRank.CubicWeilArch
section
variable {F : Type} [MeasurableSpace F] (μ : Measure F) [SigmaFinite μ]

theorem curry_preserving (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin m) F)
      (Measure.pi (fun _ : Fin m × Fin m => μ)) (rowsMeasure m μ) := by
  apply MeasurePreserving.symm (MeasurableEquiv.curry (Fin m) (Fin m) F).symm
  refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [MeasurableEquiv.map_apply]
  have he : (MeasurableEquiv.curry (Fin m) (Fin m) F).symm ⁻¹' Set.pi univ S =
      Set.pi univ (fun i => Set.pi univ (fun j => S (i,j))) := by
    ext x
    exact ⟨fun h i _ j _ => h (i,j) trivial,fun h t _ => h t.1 trivial t.2 trivial⟩
  rw [he,rowsMeasure,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

def assemble {m n : ℕ} (e : Fin m × Fin m ≃ Fin (n+1)) (w : F × Vec n F) : Rows m F :=
  fun i j => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => F) 0).symm w (e (i,j))

theorem assemble_preserving {m n : ℕ} (e : Fin m × Fin m ≃ Fin (n+1)) :
    MeasurePreserving (assemble (F:=F) e) (μ.prod (vecMeasure n μ)) (rowsMeasure m μ) := by
  have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have h₂ := measurePreserving_piCongrLeft (fun _ : Fin m × Fin m => μ) e.symm
  convert (curry_preserving μ m).comp (h₂.comp h₁) using 1
  ext w i j
  simp [assemble,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]

def indexTwo : Fin 2 × Fin 2 ≃ Fin (3+1) where
  toFun p := ![![1,2],![3,0]] p.1 p.2
  invFun i := ![(1,1),(0,0),(0,1),(1,0)] i
  left_inv := by rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def indexThree : Fin 3 × Fin 3 ≃ Fin (8+1) where
  toFun p := ![![1,2,3],![4,5,6],![7,8,0]] p.1 p.2
  invFun i := ![(2,2),(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)] i
  left_inv := by rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
end

section
variable {F : Type} [NontriviallyNormedField F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

def scaleFactor (d : ℕ) (z : F) := ENNReal.ofReal (‖z‖⁻¹ ^ d)
def scaleLaw (μ : Measure F) (d : ℕ) : Prop :=
  ∀ z : F, z ≠ 0 → Measure.map (fun x => z*x) μ = scaleFactor d z • μ

theorem real_scale : scaleLaw (volume : Measure ℝ) 1 := by
  intro z hz
  simpa [scaleFactor,Real.norm_eq_abs,abs_inv,smul_eq_mul] using
    (Measure.map_addHaar_smul (volume : Measure ℝ) hz)

theorem complex_scale : scaleLaw (volume : Measure ℂ) 2 := by
  intro z hz
  let f := (z • (1 : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ
  have hd : LinearMap.det f = ‖z‖^2 := by
    unfold f
    rw [LinearMap.det_restrictScalars,LinearMap.det_smul,map_one,mul_one,Module.finrank_self,
      pow_one,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]
  have hne : LinearMap.det f ≠ 0 := by rw [hd]; positivity
  change Measure.map f volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hne,hd,abs_inv,abs_of_nonneg (sq_nonneg _),
    scaleFactor,inv_pow]

omit [SecondCountableTopology F] in
theorem scaleLaw.transport {E : Type} [NontriviallyNormedField E] [MeasurableSpace E] [BorelSpace E]
    (e : F ≃+* E) (he : Isometry e) {d : ℕ} {μ : Measure F} (h : scaleLaw μ d) :
    scaleLaw (μ.map e) d := by
  intro z hz
  obtain ⟨t,rfl⟩ := e.surjective z
  have ht : t ≠ 0 := by intro h0; exact hz (h0 ▸ map_zero e)
  have hm := he.continuous.measurable
  have hmul : (fun x => e t * x) ∘ e = e ∘ (fun x => t*x) := by
    funext x
    simp
  have h₁ : Measurable (fun x => e t * x) := (continuous_const.mul continuous_id).measurable
  have h₂ : Measurable (fun x => t * x) := (continuous_const.mul continuous_id).measurable
  rw [Measure.map_map h₁ hm,hmul,
    ← Measure.map_map hm h₂,h t ht,
    Measure.map_smul _ hm.aemeasurable]
  simp only [scaleFactor,he.norm_map_of_map_zero (map_zero e)]

variable (μ : Measure F) [SigmaFinite μ] {d : ℕ}

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem factor_ne_top (d : ℕ) (z : F) : scaleFactor d z ≠ ⊤ := ENNReal.ofReal_ne_top

theorem scaleLaw.vector (h : scaleLaw μ d) (n : ℕ) (z : F) (hz : z ≠ 0) :
    Measure.map (fun x : Vec n F => z • x) (vecMeasure n μ) =
      scaleFactor d z ^ n • vecMeasure n μ := by
  ext S hS
  have hf : SigmaFinite (scaleFactor d z • μ) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have hc : MeasurePreserving (fun x : Vec n F => z • x)
      (vecMeasure n μ) (vecMeasure n (scaleFactor d z • μ)) :=
    measurePreserving_pi _ _ (f:=fun _ => fun x : F => z*x)
      (fun _ => ⟨measurable_const.mul measurable_id,h z hz⟩)
  rw [hc.map_eq]
  have hp : vecMeasure n (scaleFactor d z • μ) = scaleFactor d z ^ n • vecMeasure n μ := by
    apply Measure.pi_eq
    intro T _
    rw [Measure.smul_apply,smul_eq_mul,vecMeasure,Measure.pi_pi]
    simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  rw [hp]

open QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper mixedPlaceVolume_haar

theorem mixed_scale {K : Type} [Field K] (v : InfinitePlace K) :
    scaleLaw (mixedPlaceVolume v) v.mult := by
  unfold mixedPlaceVolume
  split
  · rename_i h
    rw [h.mult_eq_one]
    exact scaleLaw.transport _ (Completion.isometryEquivRealOfIsReal h).symm.isometry_toFun real_scale
  · rename_i h
    have hc := not_isReal_iff_isComplex.mp h
    rw [hc.mult_eq_two]
    exact scaleLaw.transport _ (Completion.isometryEquivComplexOfIsComplex hc).symm.isometry_toFun complex_scale

variable [μ.IsAddLeftInvariant] [NullSingletonClass μ]

def scaleJac (d n : ℕ) (z : F) := ENNReal.ofReal (‖z‖ ^ d) ^ n

def scaleCoords {n : ℕ} (a : Vec n F) (w : F × Vec n F) : F × Vec n F :=
  (w.1, w.1 • (a + w.2))

theorem scaleCoords_measurable {n : ℕ} (a : Vec n F) :
    Measurable (scaleCoords a) :=
  measurable_fst.prodMk (measurable_fst.smul (measurable_const.add measurable_snd))

omit [SecondCountableTopology F] in
theorem scaleJac_measurable (d n : ℕ) : Measurable (scaleJac (F:=F) d n) := by
  unfold scaleJac
  fun_prop

theorem scaleCoords_preserving (h : scaleLaw μ d) {n : ℕ} (a : Vec n F) :
    MeasurePreserving (scaleCoords a)
      ((μ.withDensity (scaleJac d n)).prod (vecMeasure n μ)) (μ.prod (vecMeasure n μ)) := by
  refine ⟨scaleCoords_measurable a,?_⟩
  ext S hS
  have hm := scaleCoords_measurable a hS
  rw [Measure.map_apply (scaleCoords_measurable a) hS,Measure.prod_apply hm,Measure.prod_apply hS,
    lintegral_withDensity_eq_lintegral_mul _ (scaleJac_measurable d n) (measurable_measure_prodMk_left hm)]
  apply lintegral_congr_ae
  have hz : ∀ᵐ z ∂μ, z ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hz] with z hz
  let f (x : Vec n F) := z • (a+x)
  have hf : Measurable f := by unfold f; fun_prop
  have he : Measure.map f (vecMeasure n μ) = scaleFactor d z ^ n • vecMeasure n μ := by
    have hsmul : Measurable (fun x : Vec n F => z • x) := by fun_prop
    have hadd := measurePreserving_add_left (vecMeasure n μ) a
    rw [show f = (fun x => z • x) ∘ (fun x => a+x) from rfl,
      ← Measure.map_map hsmul hadd.measurable,hadd.map_eq,scaleLaw.vector μ h n z hz]
  change scaleJac d n z * vecMeasure n μ (f ⁻¹' (Prod.mk z ⁻¹' S)) = vecMeasure n μ (Prod.mk z ⁻¹' S)
  rw [← Measure.map_apply hf (measurable_prodMk_left hS),he,Measure.smul_apply,smul_eq_mul,
    ← mul_assoc,scaleJac,scaleFactor,← mul_pow,← ENNReal.ofReal_mul (by positivity),
    ← mul_pow,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_pow,ENNReal.ofReal_one,one_pow,one_mul]

def inflate {m n : ℕ} (φ : Vec n F → Matrix (Fin m) (Fin m) F)
    (w : F × Vec n F) : Rows m F := fun i j => (w.1 • φ w.2) i j

def chartDensity {m n : ℕ} (d : ℕ) (φ : Vec n F → Matrix (Fin m) (Fin m) F)
    (t : Vec n F) : ℝ≥0∞ := ENNReal.ofReal (‖(φ t).det‖⁻¹ ^ (m*d))

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem inflate_density {m n : ℕ} (hn : m*m = n+1) (d : ℕ)
    (φ : Vec n F → Matrix (Fin m) (Fin m) F) (z : F) (hz : z ≠ 0) (t : Vec n F) :
    scaleJac d n z * density m d (inflate φ (z,t)) =
      scaleFactor d z * chartDensity d φ t := by
  have he : m*(m*d) = d*n+d := by rw [← mul_assoc,hn,add_mul,one_mul,mul_comm n d]
  have hne := norm_ne_zero_iff.mpr hz
  unfold scaleJac density scaleFactor chartDensity
  rw [show of (inflate φ (z,t)) = z • φ t from rfl,Matrix.det_smul,Fintype.card_fin,
    norm_mul,norm_pow,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    mul_inv,← inv_pow,mul_pow,← pow_mul,← pow_mul,he,pow_add,
    ← mul_assoc,← mul_assoc,← mul_pow,mul_inv_cancel₀ hne,one_pow,one_mul]

def central (μ : Measure F) (d : ℕ) := μ.withDensity (scaleFactor d)

omit [SecondCountableTopology F] in
theorem scaleFactor_measurable (d : ℕ) : Measurable (scaleFactor (F:=F) d) := by
  unfold scaleFactor
  fun_prop

theorem inflate_gauge (h : scaleLaw μ d) {m n : ℕ} (hn : m*m = n+1)
    (e : Fin m × Fin m ≃ Fin (n+1)) (a : Vec n F)
    (φ : Vec n F → Matrix (Fin m) (Fin m) F)
    (he : inflate φ = assemble e ∘ scaleCoords a) (hm : Measurable (chartDensity d φ)) :
    MeasurePreserving (inflate φ)
      ((central μ d).prod ((vecMeasure n μ).withDensity (chartDensity d φ))) (gauge m d μ) := by
  have hp : MeasurePreserving (inflate φ)
      ((μ.withDensity (scaleJac d n)).prod (vecMeasure n μ)) (rowsMeasure m μ) := by
    rw [he]
    exact (assemble_preserving μ e).comp (scaleCoords_preserving μ h a)
  refine ⟨hp.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply hp.measurable hS,central,prod_withDensity (scaleFactor_measurable d) hm,
    withDensity_apply _ (hp.measurable hS),gauge,withDensity_apply _ hS,
    ← hp.setLIntegral_comp_preimage hS (density_measurable m d),prod_withDensity_left (scaleJac_measurable d n),
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (show Measurable (fun z : F × Vec n F => scaleJac d n z.1) from
        (scaleJac_measurable d n).comp measurable_fst)
      (show Measurable (fun z => density m d (inflate φ z)) from
        (density_measurable m d).comp hp.measurable) (hp.measurable hS)]
  apply lintegral_congr_ae
  have hz : ∀ᵐ z ∂μ, z ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hz)] with w hw
  exact (inflate_density hn d φ w.1 hw w.2).symm

theorem two_gauge (h : scaleLaw μ d) :
    MeasurePreserving (inflate QuarticPGLChart.mat)
      ((central μ d).prod (QuarticPGLChart.weight μ d)) (gauge 2 d μ) := by
  have he : chartDensity d (QuarticPGLChart.mat (F:=F)) = QuarticPGLChart.density d := by
    ext t
    rw [chartDensity,QuarticPGLChart.mat_det]
    rfl
  rw [QuarticPGLChart.weight,← he]
  apply inflate_gauge μ h (by decide : 2*2=3+1) indexTwo (0 : Vec 3 F)
  · have ha (w : F × Vec 3 F) :
        assemble indexTwo w = ![![w.2 0,w.2 1],![w.2 2,w.1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    funext w
    rw [Function.comp_apply,ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleCoords,inflate,QuarticPGLChart.mat,quarticProjectiveChartMatrix]
  · rw [he]
    exact QuarticPGLChart.density_measurable d

theorem three_gauge (h : scaleLaw μ d) :
    MeasurePreserving (inflate CubicArchVolume.mat)
      ((central μ d).prod (CubicArchHaar.weight μ d)) (gauge 3 d μ) := by
  apply inflate_gauge μ h (by decide : 3*3=8+1) indexThree
    (![1,0,0,0,1,0,0,0] : Vec 8 F) CubicArchVolume.mat
  · have ha (w : F × Vec 8 F) : assemble indexThree w =
        ![![w.2 0,w.2 1,w.2 2],![w.2 3,w.2 4,w.2 5],![w.2 6,w.2 7,w.1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    funext w
    rw [Function.comp_apply,ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleCoords,inflate,CubicArchVolume.mat,CubicArchVolume.tangent] <;> exact Or.inl rfl
  · exact CubicArchHaar.density_measurable d

end

section
open Measure MeasurableSpace
variable {ι : Type} [Fintype ι] {A B : ι → Type}
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
  (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i))
  [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]

/-- Dependent version of Mathlib's measurePreserving_arrowProdEquivProdArrow,
for a finite product of different archimedean completions. -/
theorem zip_preserving :
    MeasurePreserving (fun p : (∀ i, A i) × (∀ i, B i) => fun i => (p.1 i,p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi (fun i => (μ i).prod (ν i))) := by
  let f (x : ∀ i, A i × B i) := ((fun i => (x i).1),(fun i => (x i).2))
  let g (p : (∀ i, A i) × (∀ i, B i)) := fun i => (p.1 i,p.2 i)
  have hf : Measurable f := by
    exact (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  have hg : Measurable g := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have h : (Measure.pi μ).prod (Measure.pi ν) =
      Measure.map f (Measure.pi (fun i => (μ i).prod (ν i))) := by
    refine FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn))) ?_
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
      · exact (FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · rintro _ ⟨s, ⟨s, hs, rfl⟩, ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩
      rw [Measure.map_apply hf ((MeasurableSet.univ_pi (t:=s) (fun i => hs i trivial)).prod (MeasurableSet.univ_pi (t:=t) (fun i => ht i trivial))),
        show f ⁻¹' (univ.pi s ×ˢ univ.pi t) = (univ.pi fun i => s i ×ˢ t i) by
          ext; simp [f,Set.mem_pi,forall_and]]
      simp_rw [pi_pi,prod_prod,pi_pi,Finset.prod_mul_distrib]
  refine ⟨hg,?_⟩
  change Measure.map g _ = _
  rw [h,Measure.map_map hg hf,show g ∘ f = id from rfl,Measure.map_id]

end

section
open QuarticArchChart QuarticPoint
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K]

def archCentral (K : Type) [Field K] [NumberField K] :=
  Measure.pi (fun v : InfinitePlace K => central (mixedPlaceVolume v) v.mult)

local instance center_sigma (v : InfinitePlace K) :
    SigmaFinite (central (mixedPlaceVolume v) v.mult) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

local instance two_sigma (v : InfinitePlace K) :
    SigmaFinite (QuarticPGLChart.weight (mixedPlaceVolume v) v.mult) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

local instance three_sigma (v : InfinitePlace K) :
    SigmaFinite (CubicArchHaar.weight (mixedPlaceVolume v) v.mult) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

local instance archCentral_sigma : SigmaFinite (archCentral K) := by
  unfold archCentral
  infer_instance

local instance archTwo_sigma : SigmaFinite (QuarticPGLChart.archWeight (K:=K) mixedPlaceVolume) := by
  unfold QuarticPGLChart.archWeight
  infer_instance

local instance archThree_sigma : SigmaFinite (CubicArchHaar.archWeight (K:=K) mixedPlaceVolume) := by
  unfold CubicArchHaar.archWeight
  infer_instance

def archInflateTwo (w : (∀ v : InfinitePlace K,v.Completion) × QuarticPGLChart.ArchSource K)
    (v : InfinitePlace K) : Rows 2 v.Completion :=
  inflate QuarticPGLChart.mat (w.1 v,w.2 v)

def archInflateThree (w : (∀ v : InfinitePlace K,v.Completion) × CubicArchHaar.ArchSource K)
    (v : InfinitePlace K) : Rows 3 v.Completion :=
  inflate CubicArchVolume.mat (w.1 v,w.2 v)

theorem arch_two_gauge :
    MeasurePreserving archInflateTwo
      ((archCentral K).prod (QuarticPGLChart.archWeight (K:=K) mixedPlaceVolume)) (archGauge K 2) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge 2 v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have h := measurePreserving_pi _ _ (f:=fun _ => inflate QuarticPGLChart.mat)
    (fun v : InfinitePlace K => two_gauge (mixedPlaceVolume v) (mixed_scale v))
  exact h.comp (zip_preserving _ _)

theorem arch_three_gauge :
    MeasurePreserving archInflateThree
      ((archCentral K).prod (CubicArchHaar.archWeight (K:=K) mixedPlaceVolume)) (archGauge K 3) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge 3 v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have h := measurePreserving_pi _ _ (f:=fun _ => inflate CubicArchVolume.mat)
    (fun v : InfinitePlace K => three_gauge (mixedPlaceVolume v) (mixed_scale v))
  exact h.comp (zip_preserving _ _)

open CubicArchVolume

def splitTwo {F : Type} [NontriviallyNormedField F] (g : Rows 2 F) : F × Vec 3 F :=
  (g 1 1, fun i => (g 1 1)⁻¹ * g (indexTwo.symm i.succ).1 (indexTwo.symm i.succ).2)

def splitThree {F : Type} [NontriviallyNormedField F] (g : Rows 3 F) : F × Vec 8 F :=
  (g 2 2, matrixCoords ((g 2 2)⁻¹ • of g))

theorem splitTwo_inflate {F : Type} [NontriviallyNormedField F] (z : F) (hz : z ≠ 0)
    (t : Vec 3 F) : splitTwo (inflate QuarticPGLChart.mat (z,t)) = (z,t) := by
  apply Prod.ext
  · simp [splitTwo,inflate,QuarticPGLChart.mat,quarticProjectiveChartMatrix]
  · ext i
    have he : inflate QuarticPGLChart.mat (z,t) 1 1 = z := by
      simp [inflate,QuarticPGLChart.mat,quarticProjectiveChartMatrix]
    simp only [splitTwo,he]
    fin_cases i
    · exact inv_mul_cancel_left₀ hz _
    · exact inv_mul_cancel_left₀ hz _
    · exact inv_mul_cancel_left₀ hz _

theorem splitThree_inflate {F : Type} [NontriviallyNormedField F] (z : F) (hz : z ≠ 0)
    (t : Vec 8 F) : splitThree (inflate mat (z,t)) = (z,t) := by
  have he : inflate mat (z,t) 2 2 = z := by simp [inflate,mat,tangent]
  rw [splitThree,he,show of (inflate mat (z,t)) = z • mat t from rfl,
    inv_smul_smul₀ hz,matrixCoords_mat]

theorem splitTwo_measurable {F : Type} [NontriviallyNormedField F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] :
    Measurable (splitTwo (F:=F)) := by
  have h (i j : Fin 2) : Measurable (fun g : Rows 2 F => g i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact (h 1 1).prodMk (Measurable.of_eval fun i => (h 1 1).inv.mul (h _ _))

theorem splitThree_measurable {F : Type} [NontriviallyNormedField F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] :
    Measurable (splitThree (F:=F)) := by
  have h (i j : Fin 3) : Measurable (fun g : Rows 3 F => g i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact (h 2 2).prodMk (Measurable.of_eval fun i =>
    ((h 2 2).inv.mul (h (slot i).1 (slot i).2)).sub measurable_const)

theorem central_nonzero : ∀ᵐ z ∂archCentral K, ∀ v : InfinitePlace K, z v ≠ 0 := by
  rw [ae_all_iff]
  intro v
  have h : ∀ᵐ z ∂central (mixedPlaceVolume v) v.mult, z ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (compl_mem_ae_iff.mpr (measure_singleton (0 : v.Completion)))
  exact (Measure.tendsto_eval_ae_ae
    (μ:=fun w : InfinitePlace K => central (mixedPlaceVolume w) w.mult) (i:=v)).eventually h

def archSplitTwo (g : ∀ v : InfinitePlace K, Rows 2 v.Completion) :=
  ((fun v => (splitTwo (g v)).1),(fun v => (splitTwo (g v)).2))

def archSplitThree (g : ∀ v : InfinitePlace K, Rows 3 v.Completion) :=
  ((fun v => (splitThree (g v)).1),(fun v => (splitThree (g v)).2))

theorem split_two_gauge :
    MeasurePreserving archSplitTwo (archGauge K 2)
      ((archCentral K).prod (QuarticPGLChart.archWeight (K:=K) mixedPlaceVolume)) := by
  have hm : Measurable (archSplitTwo (K:=K)) :=
    (Measurable.of_eval fun v => (splitTwo_measurable.comp (measurable_pi_apply v)).fst).prodMk
      (Measurable.of_eval fun v => (splitTwo_measurable.comp (measurable_pi_apply v)).snd)
  refine ⟨hm,?_⟩
  have hh := arch_two_gauge (K:=K)
  rw [← hh.map_eq,Measure.map_map hm hh.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae central_nonzero] with w hw
  apply Prod.ext
  · exact funext fun v => congrArg Prod.fst (splitTwo_inflate (w.1 v) (hw v) (w.2 v))
  · exact funext fun v => congrArg Prod.snd (splitTwo_inflate (w.1 v) (hw v) (w.2 v))

theorem split_three_gauge :
    MeasurePreserving archSplitThree (archGauge K 3)
      ((archCentral K).prod (CubicArchHaar.archWeight (K:=K) mixedPlaceVolume)) := by
  have hm : Measurable (archSplitThree (K:=K)) :=
    (Measurable.of_eval fun v => (splitThree_measurable.comp (measurable_pi_apply v)).fst).prodMk
      (Measurable.of_eval fun v => (splitThree_measurable.comp (measurable_pi_apply v)).snd)
  refine ⟨hm,?_⟩
  have hh := arch_three_gauge (K:=K)
  rw [← hh.map_eq,Measure.map_map hm hh.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae central_nonzero] with w hw
  apply Prod.ext
  · exact funext fun v => congrArg Prod.fst (splitThree_inflate (w.1 v) (hw v) (w.2 v))
  · exact funext fun v => congrArg Prod.snd (splitThree_inflate (w.1 v) (hw v) (w.2 v))

def projectiveTwo (g : ∀ v : InfinitePlace K, Rows 2 v.Completion) :=
  Prod.map id QuarticPGLChart.archChart (archSplitTwo g)

def projectiveThree (g : ∀ v : InfinitePlace K, Rows 3 v.Completion) :=
  Prod.map id CubicArchHaar.archChart (archSplitThree g)

theorem projectiveTwo_gauge :
    MeasurePreserving projectiveTwo (archGauge K 2)
      ((archCentral K).prod (quarticWeilArchMixed K)) := by
  have h : MeasurePreserving QuarticPGLChart.archChart
      (QuarticPGLChart.archWeight (K:=K) mixedPlaceVolume) (quarticWeilArchMixed K) :=
    ⟨QuarticPGLChart.archChart_measurable,rfl⟩
  exact ((MeasurePreserving.id _).prod h).comp split_two_gauge

theorem projectiveThree_gauge :
    MeasurePreserving projectiveThree (archGauge K 3)
      ((archCentral K).prod (CubicArchHaar.mixedMeasure K)) := by
  have h : MeasurePreserving CubicArchHaar.archChart
      (CubicArchHaar.archWeight (K:=K) mixedPlaceVolume) (CubicArchHaar.mixedMeasure K) :=
    ⟨CubicArchHaar.archChart_measurable,rfl⟩
  exact ((MeasurePreserving.id _).prod h).comp split_three_gauge

/-- The central measure remains the same for GL₂ and GL₃. Changing to
twice the plane area for the projective coordinates only gives the
third and eighth powers of the complex-place correction. -/
theorem projectiveTwo_weil :
    MeasurePreserving projectiveTwo
      (((2:ℝ≥0∞)^nrComplexPlaces K)^3 • archGauge K 2)
      ((archCentral K).prod (quarticWeilArchGauge K)) := by
  have h := projectiveTwo_gauge (K:=K)
  refine ⟨h.measurable,?_⟩
  rw [Measure.map_smul _ h.measurable.aemeasurable,h.map_eq,quarticWeilArchGauge_eq,
    Measure.prod_smul_right]

theorem projectiveThree_weil :
    MeasurePreserving projectiveThree
      (((2:ℝ≥0∞)^nrComplexPlaces K)^8 • archGauge K 3)
      ((archCentral K).prod (CubicArchHaar.weilGauge K)) := by
  let : SFinite (CubicArchHaar.mixedMeasure K) := by
    obtain ⟨C,_,_,hC⟩ := CubicArchHaar.mixedMeasure_scale K
    rw [hC]
    infer_instance
  have h := projectiveThree_gauge (K:=K)
  refine ⟨h.measurable,?_⟩
  rw [Measure.map_smul _ h.measurable.aemeasurable,h.map_eq,CubicArchHaar.weilGauge_eq,
    Measure.prod_smul_right]

open MulOpposite

theorem projective_chart_two {F : Type} [NontriviallyNormedField F] (G : GL (Fin 2) F)
    (hg : G.val 1 1 ≠ 0) :
    QuarticPGLChart.chart (splitTwo (fun i j => G.val i j)).2 = op (ProjGenLinGroup.mk G) := by
  let t := (splitTwo (fun i j => G.val i j)).2
  let z := G.val 1 1
  have he : QuarticPGLChart.mat t = z⁻¹ • G.val := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact (inv_mul_cancel₀ hg).symm
  have hreg : t ∈ QuarticPGLChart.regular F := by
    change QuarticPGLChart.den t ≠ 0
    rw [← QuarticPGLChart.mat_det,he,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hg)) G.det_ne_zero
  rw [QuarticPGLChart.chart_eq hreg]
  apply congrArg op
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 z hg,Units.ext ?_⟩
  ext i j
  rw [generalLinear_right_scalar_entry]
  change z * (QuarticPGLChart.mat t) i j = _
  rw [he,Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hg]

theorem projective_chart_three {F : Type} [NontriviallyNormedField F] (G : GL (Fin 3) F)
    (hg : G.val 2 2 ≠ 0) :
    CubicArchHaar.chart (splitThree (fun i j => G.val i j)).2 = op (ProjGenLinGroup.mk G) := by
  let t := (splitThree (fun i j => G.val i j)).2
  let z := G.val 2 2
  have he : mat t = z⁻¹ • G.val := mat_matrixCoords _ (inv_mul_cancel₀ hg)
  have hreg : t ∈ CubicArchHaar.regular F := by
    change (mat t).det ≠ 0
    rw [he,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hg)) G.det_ne_zero
  rw [CubicArchHaar.chart_eq hreg]
  apply congrArg op
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 z hg,Units.ext ?_⟩
  ext i j
  rw [generalLinear_right_scalar_entry]
  change z * (mat t) i j = _
  rw [he,Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hg]

theorem arch_regular (m : ℕ) (i : Fin m) :
    ∀ᵐ g ∂archGauge K m, ∀ v : InfinitePlace K,
      (of (g v)).det ≠ 0 ∧ g v i i ≠ 0 := by
  let (v : InfinitePlace K) : SigmaFinite (gauge m v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  rw [ae_all_iff]
  intro v
  have hd : ∀ᵐ g ∂gauge m v.mult (mixedPlaceVolume v), (of g).det ≠ 0 := by
    apply (ae_withDensity_iff (density_measurable m v.mult)).mpr
    exact Eventually.of_forall fun g hg he => hg (by simp [density,he,
      Nat.ne_of_gt (Nat.mul_pos (Fin.pos i) (mult_pos (w:=v)))])
  have h₀ : ∀ᵐ x ∂vecMeasure m (mixedPlaceVolume v), x i ≠ 0 := Measure.ae_eval_ne _ _ _
  have hi : ∀ᵐ g ∂rowsMeasure m (mixedPlaceVolume v), g i i ≠ 0 :=
    (Measure.tendsto_eval_ae_ae
      (μ:=fun _ : Fin m => vecMeasure m (mixedPlaceVolume v)) (i:=i)).eventually h₀
  have h : ∀ᵐ g ∂gauge m v.mult (mixedPlaceVolume v), (of g).det ≠ 0 ∧ g i i ≠ 0 :=
    hd.and ((withDensity_absolutelyContinuous _ _).ae_le hi)
  exact (Measure.tendsto_eval_ae_ae
    (μ:=fun w : InfinitePlace K => gauge m w.mult (mixedPlaceVolume w)) (i:=v)).eventually h

end
end SelmerRank.CubicWeilArch
