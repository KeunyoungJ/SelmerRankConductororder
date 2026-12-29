import SelmerRank.QuarticArchDiscreteGroup
import SelmerRank.DiscreteGroupFundamentalDomain
import SelmerRank.ExactOrbitUnfolding
import Mathlib.MeasureTheory.Measure.Haar.Basic

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical MatrixGroups NumberField Topology Pointwise ENNReal

namespace SelmerRank

instance projectiveGL_secondCountable {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R] :
    SecondCountableTopology (PGL(n,R)) := by
  let : SecondCountableTopology (Matrix n n R) := by
    change SecondCountableTopology (n→n→R)
    infer_instance
  let : SecondCountableTopology ((Matrix n n R)ᵐᵒᵖ) :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (Matrix n n R × (Matrix n n R)ᵐᵒᵖ) := inferInstance
  let : SecondCountableTopology (GL n R) := by
    change SecondCountableTopology (Matrix n n R)ˣ
    exact Units.isEmbedding_embedProduct.secondCountableTopology
  exact Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk

variable {K : Type} [Field K] [NumberField K]

instance quarticArchGroup_secondCountable : SecondCountableTopology (QuarticArchGroup K) := by
  let (v : InfinitePlace K) : SecondCountableTopology v.Completion :=
    (Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let (v : InfinitePlace K) : SecondCountableTopology (PGL(Fin 2,v.Completion))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  change SecondCountableTopology (∀ v : InfinitePlace K,(PGL(Fin 2,v.Completion))ᵐᵒᵖ)
  infer_instance

instance quarticArchGroup_measurableSpace : MeasurableSpace (QuarticArchGroup K) :=
  borel _

instance quarticArchGroup_borelSpace : BorelSpace (QuarticArchGroup K) := ⟨rfl⟩

instance quarticArchGroup_topologicalGroup : IsTopologicalGroup (QuarticArchGroup K) := by
  change IsTopologicalGroup (∀ v : InfinitePlace K,(PGL(Fin 2,v.Completion))ᵐᵒᵖ)
  infer_instance

instance quarticArchGroup_locallyCompact : LocallyCompactSpace (QuarticArchGroup K) := by
  change LocallyCompactSpace (∀ v : InfinitePlace K,(PGL(Fin 2,v.Completion))ᵐᵒᵖ)
  infer_instance

instance quarticArchGroup_t2Space : T2Space (QuarticArchGroup K) := by
  change T2Space (∀ v : InfinitePlace K,(PGL(Fin 2,v.Completion))ᵐᵒᵖ)
  infer_instance

def quarticArchHaarMeasure (K : Type) [Field K] [NumberField K] : Measure (QuarticArchGroup K) :=
  Measure.haar

instance quarticArchHaarMeasure_isHaar : (quarticArchHaarMeasure K).IsHaarMeasure := by
  unfold quarticArchHaarMeasure
  infer_instance

theorem quarticBetaArchGroup_fundamentalDomain (q : QuarticAdelicClass K) :
    ∃ F : Set (QuarticArchGroup K),MeasurableSet F ∧
      IsFundamentalDomain (quarticBetaArchGroup q) F (quarticArchHaarMeasure K) := by
  let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
  exact discreteSubgroup_fundamentalDomain (quarticBetaArchGroup q) (quarticArchHaarMeasure K)

theorem quarticArchHaarWindow_exists :
    ∃ W : Set (QuarticArchGroup K),IsCompact W ∧ W∈𝓝 1 ∧ W⁻¹=W ∧
      quarticArchHaarMeasure K W≠0 ∧ quarticArchHaarMeasure K W≠⊤ := by
  obtain ⟨S,hS,hSn⟩ := exists_compact_mem_nhds (1 : QuarticArchGroup K)
  let W := S∪S⁻¹
  have hW : IsCompact W := hS.union hS.inv
  have hWn : W∈𝓝 (1:QuarticArchGroup K) := Filter.mem_of_superset hSn Set.subset_union_left
  refine ⟨W,hW,hWn,?_ ,?_ ,hW.measure_lt_top.ne⟩
  · change (S∪S⁻¹)⁻¹=S∪S⁻¹
    ext g
    simp [or_comm]
  · exact (Measure.measure_pos_of_mem_nhds (quarticArchHaarMeasure K) hWn).ne'

end SelmerRank
