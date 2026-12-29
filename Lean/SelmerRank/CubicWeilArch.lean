import SelmerRank.CubicWeilValue
import Mathlib.MeasureTheory.Group.Prod

/-!
A local first-column disintegration of the ordinary GL₃ gauge. Three
elementary shears preserve the additive Haar measure of the two free
columns for every first column. Outside the null set x₀ = 0 they give
an SL₃ section taking e₁ to x.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter
open scoped Classical ENNReal MatrixGroups Topology

namespace SelmerRank.CubicWeilArch
variable {F : Type} [NontriviallyNormedField F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

abbrev Vec (m : ℕ) (F : Type) := Fin m → F
abbrev Rows (m : ℕ) (F : Type) := Fin m → Vec m F
abbrev FreeRows (F : Type) := Vec 2 F × Rows 2 F

abbrev vecMeasure (m : ℕ) (μ : Measure F) := Measure.pi (fun _ : Fin m => μ)
abbrev rowsMeasure (m : ℕ) (μ : Measure F) := Measure.pi (fun _ : Fin m => vecMeasure m μ)
abbrev freeMeasure (μ : Measure F) := (vecMeasure 2 μ).prod (rowsMeasure 2 μ)

def lower (a b : F) (p : FreeRows F) : FreeRows F :=
  (p.1, ![a • p.1,b • p.1] + p.2)

def upper (a : F) (p : FreeRows F) : FreeRows F :=
  (a • p.2 0 + p.1,p.2)

variable (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem lower_preserving (a b : F) :
    MeasurePreserving (lower a b) (freeMeasure μ) (freeMeasure μ) := by
  have h : Measurable (fun u : Vec 2 F => ![a • u,b • u]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp <;> fun_prop
  let : (rowsMeasure 2 μ).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin 2 => vecMeasure 2 μ)
  exact (MeasurePreserving.id (vecMeasure 2 μ)).skew_product
    (g:=fun u B => ![a • u,b • u] + B)
    ((h.comp measurable_fst).add measurable_snd)
    (Eventually.of_forall fun u => (measurePreserving_add_left (rowsMeasure 2 μ) _).map_eq)

theorem upper_preserving (a : F) :
    MeasurePreserving (upper a) (freeMeasure μ) (freeMeasure μ) := by
  have h : Measurable (fun B : Rows 2 F => a • B 0) := by fun_prop
  have h' : MeasurePreserving (fun p : Rows 2 F × Vec 2 F => (p.1,a • p.1 0 + p.2))
      ((rowsMeasure 2 μ).prod (vecMeasure 2 μ)) ((rowsMeasure 2 μ).prod (vecMeasure 2 μ)) :=
    (MeasurePreserving.id (rowsMeasure 2 μ)).skew_product
      (g:=fun B u => a • B 0 + u)
      ((h.comp measurable_fst).add measurable_snd)
      (Eventually.of_forall fun B => (measurePreserving_add_left (vecMeasure 2 μ) _).map_eq)
  exact Measure.measurePreserving_swap.comp (h'.comp Measure.measurePreserving_swap)

def tails (x : Vec 3 F) : FreeRows F → FreeRows F :=
  lower ((x 1 - 1)/x 0) (x 2/x 0) ∘ upper (x 0 - 1) ∘ lower 1 0

theorem tails_preserving (x : Vec 3 F) :
    MeasurePreserving (tails x) (freeMeasure μ) (freeMeasure μ) :=
  (lower_preserving μ _ _).comp ((upper_preserving μ _).comp (lower_preserving μ _ _))

def insert (x : Vec 3 F) (p : FreeRows F) : Rows 3 F :=
  fun i => ![x i,(![p.1,p.2 0,p.2 1] i) 0,(![p.1,p.2 0,p.2 1] i) 1]

def join (w : Vec 3 F × FreeRows F) := insert w.1 (tails w.1 w.2)

omit [μ.IsAddLeftInvariant] [NontriviallyNormedField F] [BorelSpace F] [SecondCountableTopology F] in
theorem insert_preserving :
    MeasurePreserving (Function.uncurry (insert (F:=F)))
      ((vecMeasure 3 μ).prod (freeMeasure μ)) (rowsMeasure 3 μ) := by
  have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => vecMeasure 2 μ) 0).symm
  have h₂ := (measurePreserving_arrowProdEquivProdArrow F (Vec 2 F) (Fin 3)
    (fun _ => μ) (fun _ => vecMeasure 2 μ)).symm
  have h₃ := measurePreserving_pi (fun _ : Fin 3 => μ.prod (vecMeasure 2 μ))
    (fun _ => vecMeasure 3 μ)
    (f:=fun _ => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => F) 0).symm)
    (fun _ => (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0).symm)
  convert h₃.comp (h₂.comp ((MeasurePreserving.id (vecMeasure 3 μ)).prod h₁)) using 1
  ext p i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lower_measurable {X : Type} [MeasurableSpace X] {a b : X → F} {p : X → FreeRows F}
    (ha : Measurable a) (hb : Measurable b) (hp : Measurable p) :
    Measurable (fun t => lower (a t) (b t) (p t)) := by
  have h : Measurable (fun t => ![a t • (p t).1,b t • (p t).1]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact ha.smul hp.fst
    · exact hb.smul hp.fst
  exact hp.fst.prodMk (h.add hp.snd)

theorem upper_measurable {X : Type} [MeasurableSpace X] {a : X → F} {p : X → FreeRows F}
    (ha : Measurable a) (hp : Measurable p) :
    Measurable (fun t => upper (a t) (p t)) :=
  ((ha.smul ((measurable_pi_apply 0).comp hp.snd)).add hp.fst).prodMk hp.snd

theorem tails_measurable : Measurable (Function.uncurry (tails (F:=F))) := by
  have h (i : Fin 3) : Measurable (fun w : Vec 3 F × FreeRows F => w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact lower_measurable (((h 1).sub measurable_const).div (h 0)) ((h 2).div (h 0))
    (upper_measurable ((h 0).sub measurable_const)
      (lower_measurable measurable_const measurable_const measurable_snd))

theorem join_preserving :
    MeasurePreserving (join (F:=F)) ((vecMeasure 3 μ).prod (freeMeasure μ)) (rowsMeasure 3 μ) :=
  (insert_preserving μ).comp ((MeasurePreserving.id (vecMeasure 3 μ)).skew_product
    (g:=tails) tails_measurable (Eventually.of_forall fun x => (tails_preserving μ x).map_eq))

section
omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

def sectionMat (x : Vec 3 F) : Matrix (Fin 3) (Fin 3) F :=
  !![x 0, x 0 - 1, 0;
     x 1, 1 + ((x 1 - 1)/x 0) * (x 0 - 1), 0;
     x 2, (x 2/x 0) * (x 0 - 1), 1]

def block (p : FreeRows F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, p.1 0, p.1 1; 0, p.2 0 0, p.2 0 1; 0, p.2 1 0, p.2 1 1]

theorem section_det (x : Vec 3 F) (hx : x 0 ≠ 0) :
    (sectionMat x).det = 1 := by
  simp [sectionMat,Matrix.det_fin_three]
  field_simp
  ring

theorem block_det (p : FreeRows F) :
    (block p).det = Matrix.det (of p.2) := by
  simp [block,Matrix.det_fin_three,Matrix.det_fin_two]

theorem join_first (w : Vec 3 F × FreeRows F) (i : Fin 3) : join w i 0 = w.1 i := by
  rfl

theorem join_eq (x : Vec 3 F) (hx : x 0 ≠ 0) (p : FreeRows F) :
    of (join (x,p)) = sectionMat x * block p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [join,insert,tails,lower,upper,sectionMat,block,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> rfl

theorem join_det (x : Vec 3 F) (hx : x 0 ≠ 0) (p : FreeRows F) :
    Matrix.det (of (join (x,p))) = Matrix.det (of p.2) := by
  rw [join_eq x hx p,Matrix.det_mul,section_det x hx,one_mul,block_det]

def combine (p q : FreeRows F) : FreeRows F :=
  (q.1 + vecMul p.1 (of q.2),fun i j => (of p.2 * of q.2) i j)

theorem block_mul (p q : FreeRows F) :
    block (combine p q) = block p * block q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [combine,block,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three,add_assoc]

theorem join_block (x : Vec 3 F) (hx : x 0 ≠ 0) (p q : FreeRows F) :
    of (join (x,combine p q)) = of (join (x,p)) * block q := by
  rw [join_eq x hx,join_eq x hx,block_mul,Matrix.mul_assoc]

end

def density (m d : ℕ) (g : Rows m F) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Matrix.det (of g)‖⁻¹ ^ (m*d))

theorem density_measurable (m d : ℕ) : Measurable (density (F:=F) m d) := by
  have h : Continuous (fun g : Rows m F => Matrix.det (of g)) :=
    (show Continuous (fun g : Rows m F => of g) from continuous_id).matrix_det
  exact ((h.measurable.norm.inv).pow_const (m*d)).ennreal_ofReal

def gauge (m d : ℕ) (μ : Measure F) : Measure (Rows m F) :=
  (rowsMeasure m μ).withDensity (density m d)

def residual (d : ℕ) (g : Rows 2 F) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Matrix.det (of g)‖⁻¹ ^ d)

theorem residual_measurable (d : ℕ) : Measurable (residual (F:=F) d) := by
  have h : Continuous (fun g : Rows 2 F => Matrix.det (of g)) :=
    (show Continuous (fun g : Rows 2 F => of g) from continuous_id).matrix_det
  exact ((h.measurable.norm.inv).pow_const d).ennreal_ofReal

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem density_join (d : ℕ) (x : Vec 3 F) (hx : x 0 ≠ 0) (p : FreeRows F) :
    density 3 d (join (x,p)) = density 2 d p.2 * residual d p.2 := by
  unfold density residual
  rw [join_det x hx,show 3*d=2*d+d by omega,pow_add,ENNReal.ofReal_mul (by positivity)]

theorem join_gauge [NullSingletonClass μ] (d : ℕ) :
    MeasurePreserving (join (F:=F))
      ((vecMeasure 3 μ).prod ((vecMeasure 2 μ).prod ((gauge 2 d μ).withDensity (residual d))))
      (gauge 3 d μ) := by
  have h := join_preserving μ
  refine ⟨h.measurable,?_⟩
  have hd : Measurable (fun z : FreeRows F => ((density 2 d * residual d) : Rows 2 F → ℝ≥0∞) z.2) :=
    ((density_measurable 2 d).mul (residual_measurable d)).comp measurable_snd
  unfold gauge
  rw [← withDensity_mul _ (density_measurable 2 d) (residual_measurable d),
    prod_withDensity_right ((density_measurable 2 d).mul (residual_measurable d)),
    prod_withDensity_right hd]
  ext S hS
  rw [Measure.map_apply h.measurable hS,withDensity_apply _ (h.measurable hS),withDensity_apply _ hS,
    ← h.setLIntegral_comp_preimage hS (density_measurable 3 d)]
  apply lintegral_congr_ae
  have ha : ∀ᵐ x ∂vecMeasure 3 μ, x 0 ≠ 0 := Measure.ae_eval_ne _ _ _
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae ha)] with w hw
  exact (density_join d w.1 hw w.2).symm

section
open NumberField NumberField.InfinitePlace QuarticArchChart
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper mixedPlaceVolume_haar

def archGauge (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  Measure.pi (fun v : InfinitePlace K => gauge m v.mult (mixedPlaceVolume v))

def archSourceMeasure (K : Type) [Field K] [NumberField K] :=
  Measure.pi (fun v : InfinitePlace K =>
    (vecMeasure 3 (mixedPlaceVolume v)).prod ((vecMeasure 2 (mixedPlaceVolume v)).prod
      ((gauge 2 v.mult (mixedPlaceVolume v)).withDensity (residual v.mult))))

theorem arch_join :
    MeasurePreserving (fun w v => join (w v)) (archSourceMeasure K) (archGauge K 3) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge 3 v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  exact measurePreserving_pi _ _ (f:=fun _ => join)
    (fun v => join_gauge (mixedPlaceVolume v) v.mult)
end

end SelmerRank.CubicWeilArch
