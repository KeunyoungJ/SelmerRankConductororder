import SelmerRank.CubicIntegralGroup
import SelmerRank.CubicTruncation
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField Topology nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicRationalArchMap : (PGL(Fin 3,K))ᵐᵒᵖ→*CubicArchGroup K where
  toFun g v := op (ProjGenLinGroup.map (algebraMap K v.Completion) g.unop)
  map_one' := by funext v; simp
  map_mul' g h := by funext v; simp


def cubicIntegralArchGroup (K : Type) [Field K] [NumberField K] : Subgroup (CubicArchGroup K) :=
  (cubicAdjointIntegralGroup K).map cubicRationalArchMap

def cubicBetaArchGroup (q : CubicFiniteAdeles K) : Subgroup (CubicArchGroup K) :=
  (cubicBetaGroup q).map cubicRationalArchMap

omit [NumberField K] in
theorem cubicRationalArchMap_mk (A : GL (Fin 3) K) :
    cubicRationalArchMap (op (ProjGenLinGroup.mk A)) = CubicSiegel.rationalElement A := by
  funext v
  change op (ProjGenLinGroup.map (algebraMap K v.Completion) (ProjGenLinGroup.mk A))=_
  rw [ProjGenLinGroup.map_mk]
  rfl

theorem cubicBetaArchGroup_countable (q : CubicFiniteAdeles K) : Countable (cubicBetaArchGroup q) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable (Matrix (Fin 3) (Fin 3) K) := by
    change Countable (Fin 3→Fin 3→K)
    infer_instance
  let : Countable (GL (Fin 3) K) := Units.val_injective.countable
  let : Countable (PGL(Fin 3,K)) := ProjGenLinGroup.mk_surjective.countable
  let : Countable ((PGL(Fin 3,K))ᵐᵒᵖ) := MulOpposite.unop_injective.countable
  let f : cubicBetaGroup q→cubicBetaArchGroup q := fun g=>
    ⟨cubicRationalArchMap g.val,⟨g.val,g.property,rfl⟩⟩
  apply Function.Surjective.countable (f:=f)
  rintro ⟨g,hg⟩
  obtain ⟨u,hu,he⟩ := hg
  exact ⟨⟨u,hu⟩,Subtype.ext he⟩

def cubicArchAdjointEntry (g : CubicArchGroup K) (v : InfinitePlace K) (i j r s : Fin 3) :
    v.Completion :=
  cubicAdjoint (g v).unop (Matrix.single i j 1) r s

omit [NumberField K] in
theorem cubicArchAdjointEntry_continuous (v : InfinitePlace K) (i j r s : Fin 3) :
    Continuous (fun g : CubicArchGroup K=>cubicArchAdjointEntry g v i j r s) := by
  unfold cubicArchAdjointEntry
  exact (continuous_apply s).comp ((continuous_apply r).comp
    ((cubicAdjoint_continuous (Matrix.single i j 1)).comp
      (MulOpposite.opHomeomorph.symm.continuous.comp (continuous_apply v))))

omit [NumberField K] in
theorem cubicArchAdjointEntry_rational (g : (PGL(Fin 3,K))ᵐᵒᵖ) (v : InfinitePlace K)
    (i j r s : Fin 3) :
    cubicArchAdjointEntry (cubicRationalArchMap g) v i j r s=
      algebraMap K v.Completion (cubicAdjoint g.unop (Matrix.single i j 1) r s) := by
  let φ := algebraMap K v.Completion
  have h := cubicAdjoint_map φ g.unop (Matrix.single i j 1)
  rw [Matrix.map_single,map_one] at h
  exact (congrFun (congrFun h r) s).symm

def cubicArchAdjointMixedEntry (g : CubicArchGroup K) (i j r s : Fin 3) : mixedSpace K :=
  (fun v=>Completion.extensionEmbeddingOfIsReal v.property (cubicArchAdjointEntry g v.val i j r s),
   fun v=>Completion.extensionEmbedding v.val (cubicArchAdjointEntry g v.val i j r s))

omit [NumberField K] in
theorem cubicArchAdjointMixedEntry_continuous (i j r s : Fin 3) :
    Continuous (fun g : CubicArchGroup K=>cubicArchAdjointMixedEntry g i j r s) := by
  apply Continuous.prodMk
  · exact continuous_pi fun v=>(Completion.isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
      (cubicArchAdjointEntry_continuous v.val i j r s)
  · exact continuous_pi fun v=>(Completion.isometry_extensionEmbedding v.val).continuous.comp
      (cubicArchAdjointEntry_continuous v.val i j r s)

omit [NumberField K] in
theorem cubicArchAdjointMixedEntry_rational (g : (PGL(Fin 3,K))ᵐᵒᵖ) (i j r s : Fin 3) :
    cubicArchAdjointMixedEntry (cubicRationalArchMap g) i j r s=
      mixedEmbedding K (cubicAdjoint g.unop (Matrix.single i j 1) r s) := by
  let x := cubicAdjoint g.unop (Matrix.single i j 1) r s
  apply Prod.ext
  · funext v
    change Completion.extensionEmbeddingOfIsReal v.property (cubicArchAdjointEntry _ _ _ _ _ _)=(mixedEmbedding K x).1 v
    rw [cubicArchAdjointEntry_rational,mixedEmbedding_apply_isReal]
    change Completion.extensionEmbeddingOfIsReal v.property (((WithAbs.equiv v.val.1).symm x : WithAbs v.val.1):v.val.Completion)=_
    rw [Completion.extensionEmbeddingOfIsReal_coe]
    rfl
  · funext v
    change Completion.extensionEmbedding v.val (cubicArchAdjointEntry _ _ _ _ _ _)=(mixedEmbedding K x).2 v
    rw [cubicArchAdjointEntry_rational,mixedEmbedding_apply_isComplex]
    change Completion.extensionEmbedding v.val (((WithAbs.equiv v.val.1).symm x : WithAbs v.val.1):v.val.Completion)=_
    rw [Completion.extensionEmbedding_coe]
    rfl

def cubicArchLatticeEntry
    (g : cubicIntegralArchGroup K) (i j r s : Fin 3) :
    idealLattice K 1 :=
  ⟨cubicArchAdjointMixedEntry g.val i j r s,by
    obtain ⟨u,hu,he⟩ := g.property
    rw [←he,cubicArchAdjointMixedEntry_rational,mem_idealLattice]
    refine ⟨_,?_,rfl⟩
    change _ ∈ (1 : NFFractionalIdeal K)
    rw [FractionalIdeal.mem_one_iff]
    exact (cubicAdjointIntegralGroup_iff u).mp hu i j r s⟩

theorem cubicArchLatticeEntry_continuous (i j r s : Fin 3) :
    Continuous (fun g : cubicIntegralArchGroup K=>cubicArchLatticeEntry g i j r s) := by
  apply Continuous.subtype_mk
  exact (cubicArchAdjointMixedEntry_continuous i j r s).comp continuous_subtype_val

theorem cubicArchLatticeEntry_one (g : cubicIntegralArchGroup K)
    (h : ∀ i j r s,cubicArchLatticeEntry g i j r s=cubicArchLatticeEntry 1 i j r s) :
    g=1 := by
  obtain ⟨u,hu,he⟩ := g.property
  have hu₁ : u.unop=1 := by
    apply cubicAdjoint_eq_one_of_units
    intro i j
    apply Matrix.ext
    intro r s
    have h' := congrArg Subtype.val (h i j r s)
    change cubicArchAdjointMixedEntry g.val i j r s=cubicArchAdjointMixedEntry 1 i j r s at h'
    rw [←he,←cubicRationalArchMap.map_one,cubicArchAdjointMixedEntry_rational,
      cubicArchAdjointMixedEntry_rational] at h'
    exact mixedEmbedding_injective K (by simpa only [unop_one,cubicAdjoint_one] using h')
  apply Subtype.ext
  rw [←he,show u=1 from unop_injective hu₁,map_one]
  rfl

/-- Discreteness of the rational matrix-order stabilizer. -/
theorem cubicIntegralArchGroup_discrete : DiscreteTopology (cubicIntegralArchGroup K) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have hO (i j r s : Fin 3) : IsOpen {g : cubicIntegralArchGroup K |
      cubicArchLatticeEntry g i j r s=cubicArchLatticeEntry 1 i j r s} :=
    (isOpen_discrete ({cubicArchLatticeEntry 1 i j r s} : Set (idealLattice K 1))).preimage
      (cubicArchLatticeEntry_continuous i j r s)
  have he : ({1} : Set (cubicIntegralArchGroup K))=
      {g | ∀ i j r s,cubicArchLatticeEntry g i j r s=cubicArchLatticeEntry 1 i j r s} := by
    ext g
    change g=1 ↔ _
    constructor
    · rintro rfl i j r s
      rfl
    · exact cubicArchLatticeEntry_one g
  rw [he]
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>
    isOpen_iInter_of_finite fun r=>isOpen_iInter_of_finite fun s=>hO i j r s




theorem mapped_finiteRelIndex_of_right_cosets {G L : Type} [Group G] [Group L] (φ : G →* L)
    (H M : Subgroup G) (h : ∃ D : Finset G, ∀ g ∈ M, ∃ d ∈ D, g*d⁻¹ ∈ H) :
    (H.map φ).IsFiniteRelIndex (M.map φ) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex,Subgroup.finiteIndex_iff_finite_quotient]
  obtain ⟨D,hD⟩ := h
  let Q := M.map φ ⧸ (H.map φ).subgroupOf (M.map φ)
  have he (q : Q) : ∃ d : D, q.out.val⁻¹ * φ d.val⁻¹ ∈ H.map φ := by
    obtain ⟨g,hg,he⟩ := q.out.property
    obtain ⟨d,hd,hgd⟩ := hD _ (M.inv_mem hg)
    refine ⟨⟨d,hd⟩,_,hgd,?_⟩
    rw [map_mul,map_inv,he]
  choose f hf using he
  apply Finite.of_injective f
  intro q r hqr
  have hh := (H.map φ).mul_mem (hf q) ((H.map φ).inv_mem (hf r))
  rw [hqr,_root_.mul_inv_rev,inv_inv,←mul_assoc,mul_inv_cancel_right] at hh
  have hr : (QuotientGroup.mk q.out : Q)=QuotientGroup.mk r.out := QuotientGroup.eq.mpr hh
  exact q.out_eq.symm.trans (hr.trans r.out_eq)

theorem cubicBetaArchGroup_commensurable (q : CubicFiniteAdeles K) :
    (cubicIntegralArchGroup K).Commensurable (cubicBetaArchGroup q) := by
  constructor
  · exact mapped_finiteRelIndex_of_right_cosets _ _ _ (cubicAdjointIntegralGroup_finite_cosets q)
  · exact mapped_finiteRelIndex_of_right_cosets _ _ _ (cubicBetaGroup_finite_cosets q)

theorem cubicBetaArchGroup_discrete (q : CubicFiniteAdeles K) :
    DiscreteTopology (cubicBetaArchGroup q) :=
  (cubicBetaArchGroup_commensurable q).discreteTopology_iff.mp cubicIntegralArchGroup_discrete

end SelmerRank
