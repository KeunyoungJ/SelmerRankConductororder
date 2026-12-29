import SelmerRank.HigherArchOutput
import SelmerRank.HigherArchRootDerivative
import SelmerRank.HigherArchLayerSum

/-! The archimedean sections use the two exterior roots only at
real three-root places. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology Set
open scoped Classical NumberField ENNReal NNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice HigherWeilNormalized
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K]

def sectionsFour (σ : ArchSectionLabels K) (b : ArchSectionIndex σ) : OrbitSections K 20 where
  real v := if σ v.val then rootBranch (b v.val).val else sectionFour
  complex _ := sectionFour

def sectionsFive (K : Type) [Field K] : OrbitSections K 50 where
  real _ := sectionFive
  complex _ := sectionFive

theorem output_cut_four (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (p : ArchPair K) (hp : mixedPair p ∈ tupleBase σ)
    (c : ℝ≥0) (hc : ENNReal.ofReal
      (‖(QuadricWeilCalibration.sectionJacobian:ℝ)‖^Module.finrank ℚ K) < c) :
    ∃ U ∈ 𝓝 ((0 : Space 18 K),p), InjOn (chartOutput HigherWeilLocalCharts.four (sectionsFour σ b)) U ∧
      ∀ T ⊆ U, volume (chartOutput HigherWeilLocalCharts.four (sectionsFour σ b) '' T) ≤ c * volume T := by
  refine output_cut _ _ _ _ QuadricWeilCalibration.sectionJacobian_ne ?_
    (fun _ => section_chart_four _) c hc
  intro v
  have h := hp v.val (mem_univ _)
  change mixedPair p v.val ∈ placeBase v.val (σ v.val) at h
  rw [base_real _ v.property] at h
  have h' : (![p.1.1 v,p.2.1 v] : Fin 2 → ℝ) ∈ realBase (σ v.val) := by
    change QuarticArchChart.coords (Completion.ringEquivRealOfIsReal v.property) 2 (mixedPair p v.val) ∈ realBase (σ v.val) at h
    convert h using 1
    funext i
    fin_cases i <;> simp [QuarticArchChart.coords,mixedPair,archCompletionOfMixed,v.property]
  by_cases hs : σ v.val = true
  · have ht : threeReal (p.1.1 v) (p.2.1 v) := of_decide_eq_true (h'.2.trans hs)
    simp only [sectionsFour,hs,ite_true]
    exact root_chart _ _ ht
  · simp only [sectionsFour,ite_eq_right hs]
    exact section_chart_four _

theorem output_cut_five (p : ArchPair K) (c : ℝ≥0)
    (hc : ENNReal.ofReal (‖(PfaffianWeilSection.sectionJacobian:ℝ)‖^Module.finrank ℚ K) < c) :
    ∃ U ∈ 𝓝 ((0 : Space 48 K),p), InjOn (chartOutput HigherWeilLocalCharts.five (sectionsFive K)) U ∧
      ∀ T ⊆ U, volume (chartOutput HigherWeilLocalCharts.five (sectionsFive K) '' T) ≤ c * volume T :=
  output_cut _ _ _ _ PfaffianWeilSection.sectionJacobian_ne
    (fun _ => section_chart_five _) (fun _ => section_chart_five _) c hc

end SelmerRank.HigherSiegel
