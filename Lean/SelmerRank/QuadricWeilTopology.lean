import SelmerRank.HigherWeilDiscrete
import SelmerRank.PfaffianWeilTopology
import SelmerRank.QuadricWeilAdeles

/-! The level-four group has locally compact second countable topology
with an exact measurable right selector for the rational action. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
noncomputable section
open MeasureTheory Matrix Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.QuadricWeilTopology
open QuadricWeilGroup QuadricWeilLocal QuadricWeilAdeles
open HigherWeilDiscrete WeilExtension
variable {K F E : Type} [Field K] [NumberField K] [Field F] [Field E]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

def coeff : GroupFour F → Index 2 4 → F :=
  Quotient.lift (fun g : Kernel F => entries g.val.1 g.val.2) (by
    intro g h he
    have hrel : g⁻¹ * h ∈ (central (F:=F)).range := QuotientGroup.leftRel_apply.mp he
    obtain ⟨t,ht⟩ := hrel
    have h' : h = g * central t := by rw [ht,mul_inv_cancel_left]
    rw [h']
    exact (entries_scalar g.val.1 g.val.2 t).symm)

theorem coeff_project (h : Kernel F) : coeff (project h) = entries h.val.1 h.val.2 := rfl

theorem coeff_separate (g : GroupFour F) (hg : coeff g = coeff 1) : g = 1 := by
  obtain ⟨h,rfl⟩ := project_surjective g
  obtain ⟨t,ht,ht'⟩ := entries_one h.val.1 h.val.2 hg
  have he : h = central t := Subtype.ext (Prod.ext ht ht')
  rw [he,project_central]

theorem coeff_map (φ : F →+* E) (g : GroupFour F) (i : Index 2 4) :
    coeff (liftGroup φ g) i = φ (coeff g i) := by
  obtain ⟨h,rfl⟩ := project_surjective g
  exact entries_map _ _ φ i

theorem coeff_continuous [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F]
    (i : Index 2 4) : Continuous (fun g : GroupFour F => coeff g i) := by
  refine (QuotientGroup.isQuotientMap_mk (central (F:=F)).range).continuous_iff.mpr ?_
  exact entries_continuous (continuous_subtype_val.fst) (continuous_subtype_val.snd) i

theorem coeff_integral (v : FinitePrime K) {g : GroupFour (LocalField v)} (hg : g ∈ groupU v)
    (i : Index 2 4) : localValuation v (coeff g i) ≤ 1 := by
  obtain ⟨h,hh,rfl⟩ := hg
  obtain ⟨ha,hb⟩ := (mem_pair v _).mp hh
  exact entries_integral v ha hb i

section Topology
variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

theorem closed_center : IsClosed ((central (F:=F)).range : Set (Kernel F)) := by
  have he : ((central (F:=F)).range : Set (Kernel F)) =
      ⋂ i : Index 2 4, {h | entries h.val.1 h.val.2 i = entries 1 1 i} := by
    ext h
    rw [mem_iInter]
    constructor
    · rintro ⟨t,rfl⟩ i
      change coeff (project (central t)) i = _
      rw [project_central]
      rfl
    · intro h'
      obtain ⟨t,ha,hb⟩ := entries_one h.val.1 h.val.2 (funext h')
      exact ⟨t,Subtype.ext (Prod.ext ha.symm hb.symm)⟩
  rw [he]
  refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
  exact entries_continuous continuous_subtype_val.fst continuous_subtype_val.snd i

theorem closed_kernel : IsClosed (Kernel F : Set (PairGL F)) := by
  have he : (Kernel F : Set (PairGL F)) = {p | p.1.val.det ^ 1 * p.2.val.det = 1} :=
    Set.ext (fun _ => Units.ext_iff)
  rw [he]
  have h (n : ℕ) : Continuous (fun g : GL (Fin n) F => g.val.det) :=
    Units.continuous_val.matrix_det
  exact isClosed_eq ((((h 2).comp continuous_fst).pow 1).mul ((h 4).comp continuous_snd)) continuous_const

instance group_t1 : T1Space (GroupFour F) :=
  QuotientGroup.t1Space_iff.mpr closed_center

instance kernel_local [LocallyCompactSpace F] : LocallyCompactSpace (Kernel F) := by
  let (n : ℕ) : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) := by
    change LocallyCompactSpace (Fin n → Fin n → F)
    infer_instance
  let (n : ℕ) : LocallyCompactSpace (GL (Fin n) F) := by
    change LocallyCompactSpace (Matrix (Fin n) (Fin n) F)ˣ
    infer_instance
  exact (closed_kernel (F:=F)).locallyCompactSpace

instance group_local [LocallyCompactSpace F] : LocallyCompactSpace (GroupFour F) := by
  change LocallyCompactSpace (Kernel F ⧸ central.range)
  infer_instance

instance kernel_second [SecondCountableTopology F] : SecondCountableTopology (Kernel F) := by
  let : SecondCountableTopology (PairGL F) := inferInstance
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance group_second [SecondCountableTopology F] : SecondCountableTopology (GroupFour F) :=
  Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk

instance group_measurable : MeasurableSpace (GroupFour F) := borel _
instance group_borel : BorelSpace (GroupFour F) := ⟨rfl⟩

end Topology

instance groupF_second : SecondCountableTopology (GroupF K) := by
  let := finitePrime_countable (K:=K)
  exact WeilRestricted.second_countable QuadricWeilLocal.groupU QuadricWeilLocal.groupU_open

instance groupF_measurable : MeasurableSpace (GroupF K) := borel _
instance groupF_borel : BorelSpace (GroupF K) := ⟨rfl⟩

instance group_arch_second :
    SecondCountableTopology (∀ v : InfinitePlace K, GroupFour v.Completion) := by
  let (v : InfinitePlace K) : SecondCountableTopology v.Completion :=
    QuarticPGLChart.completionSecondCountable v
  infer_instance

theorem group_borel_global : BorelSpace (QuadricWeilAdeles.Group K) := by
  let (v : InfinitePlace K) : SecondCountableTopology v.Completion :=
    QuarticPGLChart.completionSecondCountable v
  unfold QuadricWeilAdeles.Group
  infer_instance

theorem group_standard : StandardBorelSpace (QuadricWeilAdeles.Group K) := by
  let := group_borel_global (K:=K)
  let (v : InfinitePlace K) : ProperSpace v.Completion := QuarticArchChart.completionProper v
  let (v : InfinitePlace K) : T2Space (GroupFour v.Completion) := inferInstance
  let : T2Space (GroupF K) := inferInstance
  let : T2Space (∀ v : InfinitePlace K, GroupFour v.Completion) := inferInstance
  apply PfaffianWeilTopology.standard_group


theorem diagonal :
    Function.Injective (δGroup K) ∧ DiscreteTopology (δGroup K).range := by
  let U : Set (QuadricWeilAdeles.Group K) := Prod.snd ⁻¹' (quotientU K : Set (GroupF K))
  let A (g : QuadricWeilAdeles.Group K) (i : Index 2 4) :=
    InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => coeff (g.1 v) i)
  refine criterion (δGroup K) (U:=U) ((quotientU_open K).preimage continuous_snd)
    (quotientU K).one_mem coeff A ?_ ?_ ?_ coeff_separate
  · intro i
    exact pack_continuous (fun v (g : QuadricWeilAdeles.Group K) => coeff (g.1 v) i) (fun v =>
      (coeff_continuous i).comp ((continuous_apply v).comp continuous_fst))
  · intro g i
    rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    exact congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace K) (funext fun v =>
      coeff_map (algebraMap K v.Completion) g i)
  · intro g hg i v
    rw [←coeff_map]
    exact coeff_integral v (hg v) i

theorem domain_exists (K : Type) [Field K] [NumberField K] :
    ∃ D : Set (QuadricWeilAdeles.Group K), MeasurableSet D ∧ RightDomain (δGroup K) D := by
  let := group_borel_global (K:=K)
  let := (diagonal (K:=K)).2
  exact exact_domain (δGroup K) diagonal.1

end SelmerRank.QuadricWeilTopology
