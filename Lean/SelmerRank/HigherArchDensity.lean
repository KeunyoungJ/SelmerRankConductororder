import SelmerRank.HigherArchRows
import SelmerRank.HigherArchSharp

/-! Density comparisons use one joint determinant factor for the
matrix pair and one scalar factor for each torus. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Matrix Filter Topology
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch CubicWeilUnfold
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}

def matrixDensity (m : ℕ) (x : Arch m K) : ℝ≥0∞ :=
  ∏ v, density m v.mult (x v)

def torusDensity (x : CubicWeilUnit.Space K) : ℝ≥0∞ :=
  ∏ v, scaleFactor v.mult (x v)

theorem matrix_density_measurable (m : ℕ) : Measurable (matrixDensity (K:=K) m) :=
  Finset.measurable_prod _ (fun v _ => (density_measurable m v.mult).comp (measurable_pi_apply v))

theorem matrix_density_eq (m : ℕ) :
    archGauge K m = (rowVolume K m).withDensity (matrixDensity m) := by
  unfold archGauge CubicWeilArch.gauge rowVolume matrixDensity
  exact pi_with_density _ _ (fun v => density_measurable m v.mult) (fun _ _ => ENNReal.ofReal_ne_top)

theorem torus_density_eq :
    archCentral K = (Measure.pi (fun v : InfinitePlace K => mixedPlaceVolume v)).withDensity
      torusDensity := by
  unfold archCentral central torusDensity
  exact pi_with_density _ _ (fun v => scaleFactor_measurable v.mult) (fun _ _ => ENNReal.ofReal_ne_top)

theorem pair_density_eq (m n : ℕ) :
    (archGauge K m).prod (archGauge K n) =
      ((rowVolume K m).prod (rowVolume K n)).withDensity
        (fun x => matrixDensity m x.1 * matrixDensity n x.2) := by
  let : SigmaFinite (rowVolume K n) := by unfold rowVolume rowsMeasure vecMeasure; infer_instance
  rw [matrix_density_eq,matrix_density_eq]
  exact prod_withDensity (matrix_density_measurable m) (matrix_density_measurable n)


theorem density_at_one {I E : Type} [Fintype I] [TopologicalSpace E] (x : E)
    (f : I → E → ℝ) (h : ∀ i, ContinuousAt (f i) x) (h₁ : ∀ i, f i x = 1)
    (h₀ : ∀ i y, 0 ≤ f i y) :
    Tendsto (fun y => ∏ i, ENNReal.ofReal (f i y)) (𝓝 x) (𝓝 1) := by
  have h' (s : Finset I) : ContinuousAt (fun y => ∏ i ∈ s, f i y) x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact continuousAt_const
    | @insert i s hi hs =>
      simp only [Finset.prod_insert hi]
      exact (h i).mul hs
  have e : (fun y => ∏ i, ENNReal.ofReal (f i y)) = fun y => ENNReal.ofReal (∏ i, f i y) := by
    funext y
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => h₀ i y)).symm
  rw [e]
  have ht := (ENNReal.continuous_ofReal.continuousAt.comp (h' Finset.univ)).tendsto
  simpa [Function.comp_def,h₁] using ht

theorem torus_density_tendsto : Tendsto (torusDensity (K:=K)) (𝓝 1) (𝓝 1) := by
  refine density_at_one (I:=InfinitePlace K) (E:=CubicWeilUnit.Space K) 1 (fun v x => ‖x v‖⁻¹ ^ v.mult) ?_ ?_ ?_
  · intro v
    exact ((continuousAt_apply v _).norm.inv₀ (by simp)).pow _
  · intro v
    simp
  · exact fun _ _ => by positivity

theorem matrix_density_tendsto (m : ℕ) :
    Tendsto (matrixDensity (K:=K) m) (𝓝 (fun _ => (1 : Matrix (Fin m) (Fin m) _))) (𝓝 1) := by
  refine density_at_one (I:=InfinitePlace K) (E:=Arch m K) (fun _ => (1 : Matrix (Fin m) (Fin m) _))
    (fun v x => ‖(of (x v)).det‖⁻¹ ^ (m*v.mult)) ?_ ?_ ?_
  · intro v
    have h : Continuous (fun x : Arch m K => (of (x v)).det) :=
      (show Continuous (fun x : Arch m K => of (x v)) from continuous_apply v).matrix_det
    exact (h.continuousAt.norm.inv₀ (by change ‖(1 : Matrix (Fin m) (Fin m) v.Completion).det‖ ≠ 0; simp)).pow _
  · intro v
    change ‖(1 : Matrix (Fin m) (Fin m) v.Completion).det‖⁻¹ ^ (m*v.mult) = 1
    simp
  · exact fun _ _ => by positivity

end SelmerRank.HigherSiegel
