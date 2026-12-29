import SelmerRank.QuadricWeilSection
import SelmerRank.HigherWeilMeasurable

/-! Borel coordinates on the actual level-four adelic group. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option Elab.async false
set_option maxRecDepth 5000
noncomputable section
open Matrix NumberField Filter Set MeasureTheory TopologicalSpace
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.QuadricWeilCoords
open QuadricWeilGroup QuadricWeilLocal QuadricWeilTopology QuadricWeilAdeles QuadricWeilSection
open PfaffianWeilAdeles (Torus TorusF Ordinary)
open HigherWeilMeasurable

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel QuarticArchChart.completionProper
  kernelMeasurable kernelBorel unit_borel gl_measurable gl_borel

variable {K : Type} [Field K] [NumberField K]

def sectionMap (x : QuadricWeilAdeles.Group K) : Ker K :=
  (fun v => (section_all (F:=v.Completion)).choose (x.1 v),
    RestrictedProduct.mk (fun v => (section_integral v).choose (x.2 v))
      (x.2.2.mono fun v hv => (section_integral v).choose_spec.2.2 _ hv))

theorem sectionMap_right (x : QuadricWeilAdeles.Group K) : pG K (sectionMap x) = x :=
  Prod.ext (funext fun v => (section_all (F:=v.Completion)).choose_spec.2 (x.1 v))
    (RestrictedProduct.ext _ _ fun v => (section_integral v).choose_spec.2.1 (x.2 v))

section Local
variable {F : Type} [Field F] [TopologicalSpace F]

variable [IsTopologicalRing F]

theorem continuous_diag : Continuous (QuadricWeilGroup.diag (F:=F)) := by
  have h : Continuous (fun t : Fˣ => (QuadricWeilGroup.diag t).val) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro j
    by_cases hj : j = 0
    · simp only [hj,ite_true]
      exact Units.continuous_val
    · simp only [hj,ite_false]
      exact continuous_const
  refine Units.continuous_iff.mpr ⟨h,?_⟩
  have he (t : Fˣ) : (QuadricWeilGroup.diag t)⁻¹ = QuadricWeilGroup.diag t⁻¹ :=
    (congrArg Prod.fst (map_inv split t)).symm
  simp_rw [he]
  exact h.comp continuous_inv

theorem continuous_split : Continuous (split (F:=F)) :=
  continuous_diag.prodMk continuous_const

theorem continuous_center : Continuous (fun t : Fˣ => (central t).val) :=
  ((continuous_scalar (m:=2)).comp (continuous_id.zpow (-2))).prodMk
    ((continuous_scalar (m:=4)).comp (continuous_id.zpow 1))

def placeCoords (z : Fˣ × Kernel F × Fˣ) : PairGL F :=
  split z.1 * (z.2.1 * central z.2.2).val

theorem continuous_placeCoords : Continuous (placeCoords (F:=F)) :=
  (continuous_split.comp continuous_fst).mul
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_center.comp (continuous_snd.comp continuous_snd)))

variable [SecondCountableTopology F] [ContinuousInv₀ F] [MeasurableSpace F] [BorelSpace F]

theorem measurable_placeCoords : Measurable (placeCoords (F:=F)) := by
  let : SecondCountableTopology Fˣ := PfaffianWeilTorus.units_second_countable _
  exact continuous_placeCoords.measurable

end Local

abbrev Input (K : Type) [Field K] [NumberField K] := Torus K × QuadricWeilAdeles.Group K × Torus K

theorem measurable_arch (v : InfinitePlace K) :
    Measurable (fun x : Input K => ((coords sectionMap x).1.1 v,(coords sectionMap x).2.1 v)) := by
  have hu : Measurable (fun x : Input K => x.1.1 v) :=
    (measurable_pi_apply v).comp measurable_fst.fst
  have hz : Measurable (fun x : Input K => (sectionMap x.2.1).1 v) :=
    (section_all (F:=v.Completion)).choose_spec.1.comp
      ((measurable_pi_apply v).comp measurable_snd.fst.fst)
  have ht : Measurable (fun x : Input K => x.2.2.1 v) :=
    (measurable_pi_apply v).comp measurable_snd.snd.fst
  change Measurable (fun x : Input K => placeCoords (x.1.1 v, (sectionMap x.2.1).1 v, x.2.2.1 v))
  exact measurable_placeCoords.comp (hu.prodMk (hz.prodMk ht))

theorem measurable_fin (v : FinitePrime K) :
    Measurable (fun x : Input K => ((coords sectionMap x).1.2 v,(coords sectionMap x).2.2 v)) := by
  have h₁ : Measurable (fun t : TorusF K => t v) := (RestrictedProduct.continuous_eval v).measurable
  have h₂ : Measurable (fun q : GroupF K => q v) := (RestrictedProduct.continuous_eval v).measurable
  have hu : Measurable (fun x : Input K => x.1.2 v) := h₁.comp measurable_fst.snd
  have hz : Measurable (fun x : Input K => (sectionMap x.2.1).2 v) :=
    (section_integral v).choose_spec.1.comp (h₂.comp measurable_snd.fst.snd)
  have ht : Measurable (fun x : Input K => x.2.2.2 v) := h₁.comp measurable_snd.snd.snd
  change Measurable (fun x : Input K => placeCoords (x.1.2 v, (sectionMap x.2.1).2 v, x.2.2.2 v))
  exact measurable_placeCoords.comp (hu.prodMk (hz.prodMk ht))

theorem measurable_coords :
    Measurable (coords (sectionMap (K:=K))) := by
  exact (ordinary_measurable (f:=fun x : Input K => (coords sectionMap x).1)
    (fun v => (measurable_arch v).fst) (fun v => (measurable_fin v).fst)).prodMk
      (ordinary_measurable (f:=fun x : Input K => (coords sectionMap x).2)
        (fun v => (measurable_arch v).snd) (fun v => (measurable_fin v).snd))

theorem embedding : MeasurableEmbedding (coords (sectionMap (K:=K))) := by
  let := ordinary_pair_countablySeparated (K:=K) 2 4
  let := torus_standard (K:=K)
  let := group_standard (K:=K)
  exact (measurable_coords (K:=K)).measurableEmbedding (coords_bijective sectionMap sectionMap_right).1

end SelmerRank.QuadricWeilCoords
