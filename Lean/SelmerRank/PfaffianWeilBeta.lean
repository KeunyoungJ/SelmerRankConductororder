import SelmerRank.PfaffianWeilCovolume
import SelmerRank.WeilBetaScale

/-! The raw archimedean covolumes for the level-five double cosets.
The finite Euler product and discriminant factor are outside the sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4500
set_option Elab.async false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.PfaffianWeilBeta
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilTopology PfaffianWeilDiscrete PfaffianWeilFive
open QuarticPoint (WeilPGL2Input)
open CubicWeilUnfold (scalar scalar_nonzero scalar_finite localFactor localFactor_nonzero localFactor_finite)
open WeilBeta

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

abbrev Arch (K : Type) [Field K] [NumberField K] := ∀ v : InfinitePlace K, GroupFive v.Completion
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

theorem factor_five : localFactor K 5 = (ENNReal.ofReal (HigherWeilFinite.localProduct K 5))^2 := by
  have h := HigherWeilFinite.product (K:=K) (n:=5) (by decide)
  rw [localFactor,← ENNReal.ofReal_pow h.2.le]
  exact congrArg ENNReal.ofReal (h.1.pow 2).tprod_eq

theorem measure_factor : measure K = (localFactor K 5 / scalar K ^ 48) • mixedMeasure K := by
  rw [factor_five,measure_eq]

theorem factor_nonzero : localFactor K 5 / scalar K ^ 48 ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero (localFactor_nonzero 5) (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top scalar_finite))

theorem factor_finite : localFactor K 5 / scalar K ^ 48 ≠ ⊤ :=
  ENNReal.div_ne_top (localFactor_finite 5) (pow_ne_zero _ scalar_nonzero)

theorem gauge_haar (hW : WeilPGL2Input K) : (gauge K).IsHaarMeasure := by
  let := group_borel_global (K:=K)
  let := measure_haar hW
  let := haar_of_scale (measure_factor (K:=K)) factor_nonzero factor_finite
  exact archMeasure_haar (mixedMeasure K) (quotientU_open K) (quotientU_compact K)

theorem classes_five (hW : WeilPGL2Input K) {β : Class K → GroupF K}
    (hβ : ∀ q, classOf (δGroup K) (quotientU K) (β q) = q) :
    localFactor K 5 / scalar K ^ 48 *
      (∑' q, MeasureTheory.covolume (gamma (β q)) (Arch K) (gauge K)) = 5 := by
  let := group_borel_global (K:=K)
  let := (diagonal (K:=K)).2
  let := measure_haar hW
  exact (covolume_scaled measure_factor factor_nonzero factor_finite arch_injective
    (quotientU_open K) (quotientU_compact K) hβ).symm.trans (adelicCovolume_five hW)

theorem class_sum (hW : WeilPGL2Input K) :
    localFactor K 5 / scalar K ^ 48 *
      (∑' q : Class K, MeasureTheory.covolume (gamma (representative q)) (Arch K) (gauge K)) = 5 :=
  classes_five hW class_representative

end SelmerRank.PfaffianWeilBeta
