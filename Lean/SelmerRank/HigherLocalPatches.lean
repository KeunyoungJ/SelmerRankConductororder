import SelmerRank.HigherLocalPatch
import SelmerRank.QuadricLocalOperator
import SelmerRank.PfaffianLocalOperator

/-! The actual normalized patches for both local matrix quotients. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.QuadricLocalPatch
open QuadricIntegralLift QuadricLocalHaar QuadricLocalBorel
open QuadricLocalOperator QuadricWeilOperator HigherLocalPatch
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "H" => QuadricWeilGroup.GroupFour (LocalField v)

def patch : Patch v 18 20 H (groupHaar v) (WeilPairAction.four F).act chartAction :=
  Patch.ofOpenEmbedding (vector v) (unitBranch v)
    ((castVec_openEmbedding v).comp (domain_clopen v).isOpen.isOpenEmbedding_subtypeVal)
    (unitBranch_openEmbedding v) (origin v) (vector_origin v) (unitBranch_origin v)
    (unitBranch_mass v) (unitBranch_act v)

theorem patch_domain : (patch v).D = D v := vector_range v

theorem patch_vector (t : domain v) : (patch v).patch (vector v t) = unitBranch v t :=
  (vector_injective v).extend_apply (unitBranch v) (fun _ => 1) t

end SelmerRank.QuadricLocalPatch

namespace SelmerRank.PfaffianLocalPatch
open PfaffianIntegralLift PfaffianLocalHaar PfaffianLocalBorel
open PfaffianLocalOperator PfaffianWeilOperator HigherLocalPatch
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "H" => PfaffianWeilGroup.GroupFive (LocalField v)

def patch : Patch v 48 50 H (groupHaar v) (WeilPairAction.five F).act chartAction :=
  Patch.ofOpenEmbedding (vector v) (unitBranch v)
    ((castVec_openEmbedding v).comp (domain_clopen v).isOpen.isOpenEmbedding_subtypeVal)
    (unitBranch_openEmbedding v) (origin v) (vector_origin v) (unitBranch_origin v)
    (unitBranch_mass v) (unitBranch_act v)

theorem patch_domain : (patch v).D = D v := vector_range v

theorem patch_vector (t : domain v) : (patch v).patch (vector v t) = unitBranch v t :=
  (vector_injective v).extend_apply (unitBranch v) (fun _ => 1) t

end SelmerRank.PfaffianLocalPatch
