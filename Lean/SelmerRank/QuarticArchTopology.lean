import SelmerRank.QuarticAdelicTopology
import SelmerRank.QuarticArchAction
import SelmerRank.ProjectiveAdjoint
import SelmerRank.QuarticAdelicClassFinite
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank

theorem group_center_isClosed {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] : IsClosed (Subgroup.center G : Set G) := by
  have he : (Subgroup.center G : Set G)={x | ∀ g : G,g*x=x*g} := by
    ext x
    exact Subgroup.mem_center_iff
  rw [he,Set.ofPred_forall]
  exact isClosed_iInter fun g=>isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

instance projectiveGL_t1Space {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] : T1Space (PGL(n,R)) := by
  change T1Space (GL n R ⧸ Subgroup.center (GL n R))
  exact QuotientGroup.t1Space_iff.mpr group_center_isClosed

instance projectiveGL_locallyCompact {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] [LocallyCompactSpace R] :
    LocallyCompactSpace (PGL(n,R)) := by
  change LocallyCompactSpace (GL n R ⧸ Subgroup.center (GL n R))
  let : LocallyCompactSpace (Matrix n n R) := by
    change LocallyCompactSpace (n→n→R)
    infer_instance
  let : LocallyCompactSpace (GL n R) := by
    change LocallyCompactSpace (Matrix n n R)ˣ
    infer_instance
  infer_instance

variable {K : Type} [Field K] [NumberField K]

local instance archTopology_charZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

def quarticRationalArchMap : (PGL(Fin 2,K))ᵐᵒᵖ→*QuarticArchGroup K where
  toFun g v := op (ProjGenLinGroup.map (algebraMap K v.Completion) g.unop)
  map_one' := by funext v; simp
  map_mul' g h := by funext v; simp

theorem quarticRationalArchMap_injective : Function.Injective (quarticRationalArchMap (K:=K)) := by
  intro g h he
  let v : InfinitePlace K := Classical.choice inferInstance
  apply unop_injective
  exact projectiveLinear_map_injective (algebraMap K v.Completion) (op_injective (congrFun he v))

theorem quarticRationalArchMap_smul (g : (PGL(Fin 2,K))ᵐᵒᵖ) (f : BinaryQuartic K) :
    quarticArchEmbedding (g • f)=quarticRationalArchMap g • quarticArchEmbedding f := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have hg : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  rw [←hg]
  funext v
  change (op (ProjGenLinGroup.mk a) • f).map (algebraMap K v.Completion)=
    op (ProjGenLinGroup.map (algebraMap K v.Completion) (ProjGenLinGroup.mk a)) •
      f.map (algebraMap K v.Completion)
  rw [ProjGenLinGroup.map_mk,quarticProjective_smul_mk,quarticProjective_smul_mk,BinaryQuartic.map_transform]
  rfl

def quarticBetaGroup (q : QuarticAdelicClass K) : Subgroup ((PGL(Fin 2,K))ᵐᵒᵖ) :=
  betaSubgroup quarticAdelicDiagonal quarticAdelicU (quarticAdelicNormalizedBeta q)

def quarticBetaArchGroup (q : QuarticAdelicClass K) : Subgroup (QuarticArchGroup K) :=
  (quarticBetaGroup q).map quarticRationalArchMap

theorem quarticBetaArch_orbit_iff (q : QuarticAdelicClass K) (f h : BinaryQuartic K) :
    quarticArchEmbedding h ∈ MulAction.orbit (quarticBetaArchGroup q) (quarticArchEmbedding f) ↔
      h∈MulAction.orbit (quarticBetaGroup q) f := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨u,hu,he⟩ := g.property
    refine ⟨⟨u,hu⟩,quarticArchEmbedding_injective ?_⟩
    change quarticArchEmbedding (u • f)=quarticArchEmbedding h
    rw [quarticRationalArchMap_smul,he]
    exact hg
  · rintro ⟨g,hg⟩
    refine ⟨⟨quarticRationalArchMap g.val,⟨g.val,g.property,rfl⟩⟩,?_⟩
    change quarticRationalArchMap g.val • quarticArchEmbedding f=quarticArchEmbedding h
    rw [←quarticRationalArchMap_smul]
    exact congrArg quarticArchEmbedding hg

end SelmerRank
