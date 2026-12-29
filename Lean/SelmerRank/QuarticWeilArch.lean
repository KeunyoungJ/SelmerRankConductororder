import SelmerRank.QuarticWeilMeasure

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Topology

namespace SelmerRank.QuarticPoint
open QuarticPGLChart QuarticArchChart
variable {K : Type} [Field K] [NumberField K]
open scoped NNReal
attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
  mixedPlaceVolume_haar

/-- Weil §2.1.1 uses i dz ∧ dż at a complex completion. This is twice
the ordinary plane area used for a coordinate of the mixed embedding. -/
def quarticWeilLocalScale (v : InfinitePlace K) : ℝ≥0 := if v.IsComplex then 2 else 1

def quarticWeilLocalAdd (v : InfinitePlace K) : Measure v.Completion :=
  quarticWeilLocalScale v • mixedPlaceVolume v

omit [NumberField K] in
theorem quarticWeilLocalAdd_pi (v : InfinitePlace K) :
    Measure.pi (fun _ : Fin 3 => quarticWeilLocalAdd v) =
      (quarticWeilLocalScale v:ℝ≥0∞)^3 • Measure.pi (fun _ : Fin 3 => mixedPlaceVolume v) := by
  unfold quarticWeilLocalAdd
  apply Measure.pi_eq
  intro S _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem quarticWeilLocalScale_prod :
    (∏ v : InfinitePlace K, (quarticWeilLocalScale v:ℝ≥0∞)) = 2^nrComplexPlaces K := by
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K => v.IsComplex)
    (fun v => (quarticWeilLocalScale v:ℝ≥0∞))]
  have h (v : {v : InfinitePlace K // v.IsComplex}) :
      (quarticWeilLocalScale v.val:ℝ≥0∞) = 2 := by simp [quarticWeilLocalScale,v.property]
  have h' (v : {v : InfinitePlace K // ¬ v.IsComplex}) :
      (quarticWeilLocalScale v.val:ℝ≥0∞) = 1 := by simp [quarticWeilLocalScale,v.property]
  simp_rw [h,h',Finset.prod_const,Finset.card_univ,one_pow,mul_one]

theorem quarticWeilArchWeight :
    archWeight (K:=K) quarticWeilLocalAdd =
      ((2:ℝ≥0∞)^nrComplexPlaces K)^3 • archWeight (K:=K) mixedPlaceVolume := by
  let (v : InfinitePlace K) : SigmaFinite (quarticWeilLocalAdd v) := by
    unfold quarticWeilLocalAdd
    infer_instance
  let (v : InfinitePlace K) : SigmaFinite (weight (quarticWeilLocalAdd v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite (weight (mixedPlaceVolume v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  have hh (v : InfinitePlace K) : weight (quarticWeilLocalAdd v) v.mult =
      (quarticWeilLocalScale v:ℝ≥0∞)^3 • weight (mixedPlaceVolume v) v.mult := by
    rw [weight,quarticWeilLocalAdd_pi,withDensity_smul_measure,weight]
  unfold archWeight
  apply Measure.pi_eq
  intro S _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [hh,Measure.smul_apply,smul_eq_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_pow,quarticWeilLocalScale_prod]

def quarticWeilArchGauge (K : Type) [Field K] [NumberField K] : Measure (QuarticArchGroup K) :=
  Measure.map archChart (archWeight (K:=K) quarticWeilLocalAdd)

theorem quarticWeilArchGauge_eq :
    quarticWeilArchGauge K = ((2:ℝ≥0∞)^nrComplexPlaces K)^3 • quarticWeilArchMixed K := by
  rw [quarticWeilArchGauge,quarticWeilArchWeight,Measure.map_smul _ archChart_measurable.aemeasurable,
    quarticWeilArchMixed]

theorem quarticWeilBaseMeasure_gauge :
    (quarticWeilFiniteHaar K).prod (quarticWeilArchGauge K) =
      ((2:ℝ≥0∞)^nrComplexPlaces K)^3 • quarticWeilBaseMeasure K := by
  rw [quarticWeilArchGauge_eq,Measure.prod_smul_right,quarticWeilBaseMeasure]

end SelmerRank.QuarticPoint
