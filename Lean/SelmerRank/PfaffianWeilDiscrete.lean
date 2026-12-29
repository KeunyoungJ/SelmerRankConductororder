import SelmerRank.HigherWeilDiscrete
import SelmerRank.PfaffianWeilTopology

/-! An exact measurable fundamental domain for the adelic level-five group. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
noncomputable section
open MeasureTheory Matrix Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.PfaffianWeilDiscrete
open PfaffianWeilGroup PfaffianWeilLocal PfaffianWeilAdeles PfaffianWeilTopology
open HigherWeilDiscrete WeilExtension
variable {K F E : Type} [Field K] [NumberField K] [Field F] [Field E]

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

def coeff : GroupFive F → Index 5 5 → F :=
  Quotient.lift (fun g : Kernel F => entries g.val.2 g.val.1) (by
    intro g h he
    have hrel : g⁻¹ * h ∈ (central (F:=F)).range := QuotientGroup.leftRel_apply.mp he
    obtain ⟨t,ht⟩ := hrel
    have h' : h = g * central t := by rw [ht,mul_inv_cancel_left]
    rw [h']
    exact (entries_scalar g.val.2 g.val.1 t).symm)

theorem coeff_project (h : Kernel F) : coeff (project h) = entries h.val.2 h.val.1 := rfl

theorem coeff_separate (g : GroupFive F) (hg : coeff g = coeff 1) : g = 1 := by
  obtain ⟨h,rfl⟩ := project_surjective g
  obtain ⟨t,ht,ht'⟩ := entries_one h.val.2 h.val.1 hg
  have he : h = central t := Subtype.ext (Prod.ext ht' ht)
  rw [he,project_central]

theorem coeff_map (φ : F →+* E) (g : GroupFive F) (i : Index 5 5) :
    coeff (liftGroup φ g) i = φ (coeff g i) := by
  obtain ⟨h,rfl⟩ := project_surjective g
  exact entries_map _ _ φ i

theorem coeff_continuous [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F]
    (i : Index 5 5) : Continuous (fun g : GroupFive F => coeff g i) := by
  refine (QuotientGroup.isQuotientMap_mk (central (F:=F)).range).continuous_iff.mpr ?_
  exact entries_continuous (continuous_subtype_val.snd) (continuous_subtype_val.fst) i

theorem coeff_integral (v : FinitePrime K) {g : GroupFive (LocalField v)} (hg : g ∈ groupU v)
    (i : Index 5 5) : localValuation v (coeff g i) ≤ 1 := by
  obtain ⟨h,hh,rfl⟩ := hg
  obtain ⟨ha,hb⟩ := (mem_pair v _).mp hh
  exact entries_integral v hb ha i

theorem diagonal :
    Function.Injective (δGroup K) ∧ DiscreteTopology (δGroup K).range := by
  let U : Set (PfaffianWeilAdeles.Group K) := Prod.snd ⁻¹' (quotientU K : Set (GroupF K))
  let A (g : PfaffianWeilAdeles.Group K) (i : Index 5 5) :=
    InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => coeff (g.1 v) i)
  refine criterion (δGroup K) (U:=U) ((quotientU_open K).preimage continuous_snd)
    (quotientU K).one_mem coeff A ?_ ?_ ?_ coeff_separate
  · intro i
    exact pack_continuous (fun v (g : PfaffianWeilAdeles.Group K) => coeff (g.1 v) i) (fun v =>
      (coeff_continuous i).comp ((continuous_apply v).comp continuous_fst))
  · intro g i
    rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    exact congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace K) (funext fun v =>
      coeff_map (algebraMap K v.Completion) g i)
  · intro g hg i v
    rw [←coeff_map]
    exact coeff_integral v (hg v) i

theorem domain_exists (K : Type) [Field K] [NumberField K] :
    ∃ D : Set (PfaffianWeilAdeles.Group K), MeasurableSet D ∧ RightDomain (δGroup K) D := by
  let := group_borel_global (K:=K)
  let := (diagonal (K:=K)).2
  exact exact_domain (δGroup K) diagonal.1

end SelmerRank.PfaffianWeilDiscrete
