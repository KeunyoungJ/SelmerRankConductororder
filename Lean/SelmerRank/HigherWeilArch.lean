import SelmerRank.CubicWeilFibre

/-! First-column disintegration in arbitrary rank at least two. The
section is a product of two lower shears and an upper shear. Each acts
by translation on one of the two free blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter
open scoped Classical ENNReal MatrixGroups Topology
namespace SelmerRank.HigherWeilArch
open CubicWeilArch (Vec Rows vecMeasure rowsMeasure density density_measurable gauge)
variable {n : ℕ} {F : Type} [NontriviallyNormedField F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

abbrev Free (n : ℕ) (F : Type) := Vec n F × Rows n F
abbrev freeMeasure (n : ℕ) (μ : Measure F) := (vecMeasure n μ).prod (rowsMeasure n μ)

def lower (a : Vec n F) (p : Free n F) : Free n F :=
  (p.1, (fun i => a i • p.1) + p.2)

def upper [NeZero n] (a : F) (p : Free n F) : Free n F :=
  (a • p.2 0 + p.1,p.2)

def insert (x : Vec (n+1) F) (p : Free n F) : Rows (n+1) F :=
  fun i => Fin.cons (x i) (Fin.cons (α:=fun _ => Vec n F) p.1 p.2 i)

def block (p : Free n F) : Matrix (Fin (n+1)) (Fin (n+1)) F :=
  of (insert (Pi.single 0 1) p)

def down (a : Vec n F) := (block (0, fun i j => (1 : Matrix (Fin n) (Fin n) F) i j)).updateCol
  0 (Fin.cons 1 a)

def up [NeZero n] (a : F) := block (Pi.single 0 a, fun i j => (1 : Matrix (Fin n) (Fin n) F) i j)

section
omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem block_det (p : Free n F) : (block p).det = (of p.2).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [block,insert,Matrix.submatrix]

theorem down_det (a : Vec n F) : (down a).det = 1 := by
  rw [det_succ_row_zero,Fin.sum_univ_succ]
  simp [down,block,insert,Matrix.submatrix]
  exact det_one

theorem up_det [NeZero n] (a : F) : (up (n:=n) a).det = 1 :=
  (block_det _).trans (det_one)

theorem down_insert (a : Vec n F) (x : Vec (n+1) F) (p : Free n F) :
    down a * of (insert x p) =
      of (insert (Fin.cons (x 0) (fun i => a i * x 0 + x i.succ)) (lower a p)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [down, block, insert, lower,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem up_insert [NeZero n] (a : F) (x : Vec (n+1) F) (p : Free n F) :
    up a * of (insert x p) =
      of (insert (Fin.cons (a * x (Fin.succ 0) + x 0) (fun i => x i.succ)) (upper a p)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [up, block, insert, upper,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,add_comm,Pi.single_apply]

variable [NeZero n]

def e : Vec n F := Pi.single 0 1
def shift (x : Vec (n+1) F) : Vec n F := fun i => (x i.succ - e i) / x 0

def sectionMat (x : Vec (n+1) F) :=
  down (shift x) * up (x 0 - 1) * down (e (n:=n) (F:=F))

def tails (x : Vec (n+1) F) : Free n F → Free n F :=
  lower (shift x) ∘ upper (x 0 - 1) ∘ lower e

def join (w : Vec (n+1) F × Free n F) := insert w.1 (tails w.1 w.2)

theorem join_first (w : Vec (n+1) F × Free n F) (i : Fin (n+1)) : join w i 0 = w.1 i := by
  simp [join,insert]

theorem join_eq (x : Vec (n+1) F) (hx : x 0 ≠ 0) (p : Free n F) :
    of (join (x,p)) = sectionMat x * block p := by
  rw [sectionMat,Matrix.mul_assoc,Matrix.mul_assoc,block,down_insert,up_insert,down_insert]
  unfold join tails
  dsimp only [Function.comp_apply]
  congr 2
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,Fin.cons_zero,Fin.cons_succ]
    simp [e]
  | succ i =>
    simp only [Fin.cons_succ,Fin.cons_zero,Pi.single_eq_same,mul_one]
    simp [shift,e,div_mul_cancel₀ _ hx]

theorem join_det (x : Vec (n+1) F) (hx : x 0 ≠ 0) (p : Free n F) :
    Matrix.det (of (join (x,p))) = Matrix.det (of p.2) := by
  rw [join_eq x hx p,sectionMat,det_mul,det_mul,det_mul,down_det,down_det,up_det,block_det]
  simp

def combine (p q : Free n F) : Free n F :=
  (q.1 + vecMul p.1 (of q.2),fun i j => (of p.2 * of q.2) i j)

omit [NeZero n] in
theorem block_mul (p q : Free n F) : block (combine p q) = block p * block q := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [combine,block,insert,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_succ]

theorem join_block (x : Vec (n+1) F) (hx : x 0 ≠ 0) (p q : Free n F) :
    of (join (x,combine p q)) = of (join (x,p)) * block q := by
  rw [join_eq x hx,join_eq x hx,block_mul,Matrix.mul_assoc]

end

variable (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem lower_preserving (a : Vec n F) :
    MeasurePreserving (lower a) (freeMeasure n μ) (freeMeasure n μ) := by
  have h : Measurable (fun u : Vec n F => (fun i => a i • u)) := by
    apply Measurable.of_eval
    intro i
    fun_prop
  let : (rowsMeasure n μ).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin n => vecMeasure n μ)
  exact (MeasurePreserving.id (vecMeasure n μ)).skew_product
    (g:=fun u B => (fun i => a i • u) + B)
    ((h.comp measurable_fst).add measurable_snd)
    (Eventually.of_forall fun u => (measurePreserving_add_left (rowsMeasure n μ) _).map_eq)

theorem upper_preserving [NeZero n] (a : F) :
    MeasurePreserving (upper a) (freeMeasure n μ) (freeMeasure n μ) := by
  have h : Measurable (fun B : Rows n F => a • B 0) := by fun_prop
  have h' : MeasurePreserving (fun p : Rows n F × Vec n F => (p.1,a • p.1 0 + p.2))
      ((rowsMeasure n μ).prod (vecMeasure n μ)) ((rowsMeasure n μ).prod (vecMeasure n μ)) :=
    (MeasurePreserving.id (rowsMeasure n μ)).skew_product
      (g:=fun B u => a • B 0 + u)
      ((h.comp measurable_fst).add measurable_snd)
      (Eventually.of_forall fun B => (measurePreserving_add_left (vecMeasure n μ) _).map_eq)
  exact Measure.measurePreserving_swap.comp (h'.comp Measure.measurePreserving_swap)

variable [NeZero n]

theorem tails_preserving (x : Vec (n+1) F) :
    MeasurePreserving (tails x) (freeMeasure n μ) (freeMeasure n μ) :=
  (lower_preserving μ _).comp ((upper_preserving μ _).comp (lower_preserving μ _))

omit [NeZero n] [μ.IsAddLeftInvariant] [NontriviallyNormedField F] [BorelSpace F] [SecondCountableTopology F] in
theorem insert_preserving :
    MeasurePreserving (Function.uncurry (insert (F:=F) (n:=n)))
      ((vecMeasure (n+1) μ).prod (freeMeasure n μ)) (rowsMeasure (n+1) μ) := by
  have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => vecMeasure n μ) 0).symm
  have h₂ := (measurePreserving_arrowProdEquivProdArrow F (Vec n F) (Fin (n+1))
    (fun _ => μ) (fun _ => vecMeasure n μ)).symm
  have h₃ := measurePreserving_pi (fun _ : Fin (n+1) => μ.prod (vecMeasure n μ))
    (fun _ => vecMeasure (n+1) μ)
    (f:=fun _ => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => F) 0).symm)
    (fun _ => (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm)
  convert h₃.comp (h₂.comp ((MeasurePreserving.id (vecMeasure (n+1) μ)).prod h₁)) using 1
  ext p i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

omit [NeZero n] in
theorem lower_measurable {X : Type} [MeasurableSpace X] {a : X → Vec n F} {p : X → Free n F}
    (ha : Measurable a) (hp : Measurable p) :
    Measurable (fun t => lower (a t) (p t)) := by
  have h : Measurable (fun t i => a t i • (p t).1) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp ha).smul hp.fst
  exact hp.fst.prodMk (h.add hp.snd)

theorem upper_measurable {X : Type} [MeasurableSpace X] {a : X → F} {p : X → Free n F}
    (ha : Measurable a) (hp : Measurable p) :
    Measurable (fun t => upper (a t) (p t)) :=
  ((ha.smul ((measurable_pi_apply 0).comp hp.snd)).add hp.fst).prodMk hp.snd

theorem tails_measurable : Measurable (Function.uncurry (tails (F:=F) (n:=n))) := by
  have h (i : Fin (n+1)) : Measurable (fun w : Vec (n+1) F × Free n F => w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hs : Measurable (fun w : Vec (n+1) F × Free n F => shift w.1) := by
    apply Measurable.of_eval
    intro i
    exact ((h i.succ).sub measurable_const).div (h 0)
  exact lower_measurable hs
    (upper_measurable ((h 0).sub measurable_const)
      (lower_measurable measurable_const measurable_snd))

theorem join_preserving :
    MeasurePreserving (join (F:=F) (n:=n)) ((vecMeasure (n+1) μ).prod (freeMeasure n μ)) (rowsMeasure (n+1) μ) :=
  (insert_preserving (n:=n) μ).comp ((MeasurePreserving.id (vecMeasure (n+1) μ)).skew_product
    (g:=tails) tails_measurable (Eventually.of_forall fun x => (tails_preserving μ x).map_eq))

def residual (d : ℕ) (g : Rows n F) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Matrix.det (of g)‖⁻¹ ^ d)

omit [NeZero n] in
theorem residual_measurable (d : ℕ) : Measurable (residual (F:=F) (n:=n) d) := by
  have h : Continuous (fun g : Rows n F => Matrix.det (of g)) :=
    (show Continuous (fun g : Rows n F => of g) from continuous_id).matrix_det
  exact ((h.measurable.norm.inv).pow_const d).ennreal_ofReal

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem density_join (d : ℕ) (x : Vec (n+1) F) (hx : x 0 ≠ 0) (p : Free n F) :
    density (n+1) d (join (x,p)) = density n d p.2 * residual (n:=n) d p.2 := by
  unfold density residual
  rw [join_det x hx,show (n+1)*d=n*d+d by ring,pow_add,ENNReal.ofReal_mul (by positivity)]

theorem join_gauge [NullSingletonClass μ] (d : ℕ) :
    MeasurePreserving (join (F:=F) (n:=n))
      ((vecMeasure (n+1) μ).prod ((vecMeasure n μ).prod ((CubicWeilArch.gauge n d μ).withDensity (residual (n:=n) d))))
      (CubicWeilArch.gauge (n+1) d μ) := by
  have h := join_preserving (n:=n) μ
  refine ⟨h.measurable,?_⟩
  have hd : Measurable (fun z : Free n F => ((density n d * residual (n:=n) d) : Rows n F → ℝ≥0∞) z.2) :=
    ((density_measurable n d).mul (residual_measurable (n:=n) d)).comp measurable_snd
  unfold CubicWeilArch.gauge
  rw [← withDensity_mul _ (density_measurable n d) (residual_measurable (n:=n) d),
    prod_withDensity_right ((density_measurable n d).mul (residual_measurable (n:=n) d)),
    prod_withDensity_right hd]
  ext S hS
  rw [Measure.map_apply h.measurable hS,withDensity_apply _ (h.measurable hS),withDensity_apply _ hS,
    ← h.setLIntegral_comp_preimage hS (density_measurable (n+1) d)]
  apply lintegral_congr_ae
  have ha : ∀ᵐ x ∂vecMeasure (n+1) μ, x 0 ≠ 0 := Measure.ae_eval_ne _ _ _
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae ha)] with w hw
  exact (density_join d w.1 hw w.2).symm

section
open NumberField NumberField.InfinitePlace QuarticArchChart
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper mixedPlaceVolume_haar

def archSourceMeasure (n : ℕ) (K : Type) [Field K] [NumberField K] :=
  Measure.pi (fun v : InfinitePlace K =>
    (vecMeasure (n+1) (mixedPlaceVolume v)).prod ((vecMeasure n (mixedPlaceVolume v)).prod
      ((CubicWeilArch.gauge n v.mult (mixedPlaceVolume v)).withDensity (residual (n:=n) v.mult))))

theorem arch_join :
    MeasurePreserving (fun w v => join (w v)) (archSourceMeasure n K) (CubicWeilArch.archGauge K (n+1)) := by
  let (v : InfinitePlace K) : SigmaFinite (CubicWeilArch.gauge (n+1) v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  exact measurePreserving_pi _ _ (f:=fun _ => join (n:=n))
    (fun v => join_gauge (n:=n) (mixedPlaceVolume v) v.mult)
end



end SelmerRank.HigherWeilArch
