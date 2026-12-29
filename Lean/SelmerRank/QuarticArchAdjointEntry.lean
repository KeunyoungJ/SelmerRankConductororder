import SelmerRank.QuarticAdjointLattice

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticArchAdjointEntry (g : QuarticArchGroup K) (v : InfinitePlace K) (i j r s : Fin 2) :
    v.Completion :=
  projectiveAdjoint (g v).unop (Matrix.single i j 1) r s

theorem quarticArchAdjointEntry_continuous (v : InfinitePlace K) (i j r s : Fin 2) :
    Continuous (fun g : QuarticArchGroup K=>quarticArchAdjointEntry g v i j r s) := by
  unfold quarticArchAdjointEntry
  exact (continuous_apply s).comp ((continuous_apply r).comp
    ((projectiveAdjoint_continuous (Matrix.single i j 1)).comp
      (MulOpposite.opHomeomorph.symm.continuous.comp (continuous_apply v))))

theorem quarticArchAdjointEntry_rational (g : (PGL(Fin 2,K))ᵐᵒᵖ) (v : InfinitePlace K)
    (i j r s : Fin 2) :
    quarticArchAdjointEntry (quarticRationalArchMap g) v i j r s=
      algebraMap K v.Completion (projectiveAdjoint g.unop (Matrix.single i j 1) r s) := by
  let φ := algebraMap K v.Completion
  have h := projectiveAdjoint_map φ g.unop (Matrix.single i j 1)
  rw [Matrix.map_single,map_one] at h
  exact (congrFun (congrFun h r) s).symm

def quarticArchAdjointMixedEntry (g : QuarticArchGroup K) (i j r s : Fin 2) : mixedSpace K :=
  (fun v=>Completion.extensionEmbeddingOfIsReal v.property (quarticArchAdjointEntry g v.val i j r s),
   fun v=>Completion.extensionEmbedding v.val (quarticArchAdjointEntry g v.val i j r s))

theorem quarticArchAdjointMixedEntry_continuous (i j r s : Fin 2) :
    Continuous (fun g : QuarticArchGroup K=>quarticArchAdjointMixedEntry g i j r s) := by
  apply Continuous.prodMk
  · exact continuous_pi fun v=>(Completion.isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
      (quarticArchAdjointEntry_continuous v.val i j r s)
  · exact continuous_pi fun v=>(Completion.isometry_extensionEmbedding v.val).continuous.comp
      (quarticArchAdjointEntry_continuous v.val i j r s)

theorem quarticArchAdjointMixedEntry_rational (g : (PGL(Fin 2,K))ᵐᵒᵖ) (i j r s : Fin 2) :
    quarticArchAdjointMixedEntry (quarticRationalArchMap g) i j r s=
      mixedEmbedding K (projectiveAdjoint g.unop (Matrix.single i j 1) r s) := by
  let x := projectiveAdjoint g.unop (Matrix.single i j 1) r s
  apply Prod.ext
  · funext v
    change Completion.extensionEmbeddingOfIsReal v.property (quarticArchAdjointEntry _ _ _ _ _ _)=(mixedEmbedding K x).1 v
    rw [quarticArchAdjointEntry_rational,mixedEmbedding_apply_isReal]
    change Completion.extensionEmbeddingOfIsReal v.property (((WithAbs.equiv v.val.1).symm x : WithAbs v.val.1):v.val.Completion)=_
    rw [Completion.extensionEmbeddingOfIsReal_coe]
    rfl
  · funext v
    change Completion.extensionEmbedding v.val (quarticArchAdjointEntry _ _ _ _ _ _)=(mixedEmbedding K x).2 v
    rw [quarticArchAdjointEntry_rational,mixedEmbedding_apply_isComplex]
    change Completion.extensionEmbedding v.val (((WithAbs.equiv v.val.1).symm x : WithAbs v.val.1):v.val.Completion)=_
    rw [Completion.extensionEmbedding_coe]
    rfl

end SelmerRank
