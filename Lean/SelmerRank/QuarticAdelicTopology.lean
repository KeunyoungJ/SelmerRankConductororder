import SelmerRank.QuarticIntegralCompact
import SelmerRank.QuarticIntegralOpen
import Mathlib.Topology.Algebra.Group.Pointwise

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

instance quarticLocalU_compactSpace (v : FinitePrime K) : CompactSpace (localQuarticU v) :=
  isCompact_iff_compactSpace.mp (localQuarticU_isCompact v)

instance quarticLocalU_openFact :
    Fact (∀ v : FinitePrime K,IsOpen (localQuarticU v : Set (LocalQuarticPGL v))) :=
  ⟨localQuarticU_isOpen⟩

theorem quarticAdelicU_isCompact :
    IsCompact (quarticAdelicU (K:=K) : Set (QuarticFiniteAdeles K)) := by
  let R := fun v : FinitePrime K=>LocalQuarticPGL v
  let A := fun v : FinitePrime K=>(localQuarticU v : Set (LocalQuarticPGL v))
  let f := RestrictedProduct.structureMap R A Filter.cofinite
  have h : Set.range f=(quarticAdelicU (K:=K) : Set (QuarticFiniteAdeles K)) :=
    RestrictedProduct.range_structureMap (𝓕:=Filter.cofinite) R A
  rw [←h]
  let : ∀ i : FinitePrime K, CompactSpace (A i) := fun i=>quarticLocalU_compactSpace i
  exact isCompact_range (RestrictedProduct.isEmbedding_structureMap (R:=R) (A:=A) (𝓕:=Filter.cofinite)).continuous

theorem quarticAdelicU_isOpen :
    IsOpen (quarticAdelicU (K:=K) : Set (QuarticFiniteAdeles K)) :=
  RestrictedProduct.isOpen_forall_mem (localQuarticU_isOpen (K:=K))

instance quarticFiniteAdeles_topologicalGroup : IsTopologicalGroup (QuarticFiniteAdeles K) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K=>LocalQuarticPGL v)
    (B:=localQuarticU)

instance quarticFiniteAdeles_locallyCompact : LocallyCompactSpace (QuarticFiniteAdeles K) := by
  exact (quarticAdelicU_isCompact (K:=K)).locallyCompactSpace_of_mem_nhds_of_group
    ((quarticAdelicU_isOpen (K:=K)).mem_nhds (quarticAdelicU (K:=K)).one_mem)

end SelmerRank
