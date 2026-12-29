import SelmerRank.QuadricWeilHaar
import SelmerRank.WeilBetaScale

/-! The raw archimedean covolumes for the level-four double cosets.
The finite Euler product and discriminant factor are outside the sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4500
set_option Elab.async false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.QuadricWeilBeta
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilTopology QuadricWeilMeasure
open QuarticPoint (WeilPGL2Input)
open CubicWeilUnfold (scalar scalar_nonzero scalar_finite localFactor localFactor_nonzero localFactor_finite)
open WeilBeta

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

abbrev Arch (K : Type) [Field K] [NumberField K] := ∀ v : InfinitePlace K, GroupFour v.Completion
abbrev Class (K : Type) [Field K] [NumberField K] := Classes (δGroup K) (quotientU K)

def gamma (b : GroupF K) : Subgroup (Arch K) := lattice (δGroup K) (quotientU K) b
def gauge (K : Type) [Field K] [NumberField K] : Measure (Arch K) :=
  archMeasure (mixedMeasure K) (quotientU K)

theorem arch_injective : Function.Injective (arch (δGroup K)) := by
  intro g h he
  have e : arch (δGroup K) (g⁻¹*h) = arch (δGroup K) 1 := by
    rw [map_mul,map_inv,he,inv_mul_cancel,map_one]
  apply inv_mul_eq_one.mp
  apply coeff_separate
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  funext i
  apply (algebraMap K v.Completion).injective
  rw [← coeff_map,← coeff_map]
  exact congrArg (fun z => coeff z i) (congrFun e v)

theorem class_countable : Countable (Class K) := countable (δGroup K) (quotientU_open K)

theorem gamma_discrete (b : GroupF K) : DiscreteTopology (gamma b) := by
  let := (diagonal (K:=K)).2
  exact lattice_discrete (δGroup K) (quotientU_compact K) b

theorem factor_nonzero : localFactor K 4 / scalar K ^ 18 ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero (localFactor_nonzero 4) (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top scalar_finite))

theorem factor_finite : localFactor K 4 / scalar K ^ 18 ≠ ⊤ :=
  ENNReal.div_ne_top (localFactor_finite 4) (pow_ne_zero _ scalar_nonzero)

theorem gauge_haar (hW : WeilPGL2Input K) : (gauge K).IsHaarMeasure := by
  let := group_borel_global (K:=K)
  let := (haar_and_covolume hW).1
  let := haar_of_scale (measure_eq (K:=K)) factor_nonzero factor_finite
  exact archMeasure_haar (mixedMeasure K) (quotientU_open K) (quotientU_compact K)

theorem classes_four (hW : WeilPGL2Input K) {β : Class K → GroupF K}
    (hβ : ∀ q, classOf (δGroup K) (quotientU K) (β q) = q) :
    localFactor K 4 / scalar K ^ 18 *
      (∑' q, MeasureTheory.covolume (gamma (β q)) (Arch K) (gauge K)) = 4 := by
  let := group_borel_global (K:=K)
  let := (diagonal (K:=K)).2
  let := (haar_and_covolume hW).1
  exact (covolume_scaled measure_eq factor_nonzero factor_finite arch_injective
    (quotientU_open K) (quotientU_compact K) hβ).symm.trans (haar_and_covolume hW).2

theorem class_sum (hW : WeilPGL2Input K) :
    localFactor K 4 / scalar K ^ 18 *
      (∑' q : Class K, MeasureTheory.covolume (gamma (representative q)) (Arch K) (gauge K)) = 4 :=
  classes_four hW class_representative

end SelmerRank.QuadricWeilBeta
