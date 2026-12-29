import SelmerRank.QuadricLocalBorel
import SelmerRank.QuadricWeilOperator
import SelmerRank.WeilPairAction

/-! A normalized open chart around the identity of the actual quotient.
It acts via the determinant-corrected operator after inversion and
transfers additive measure to the ambient local Haar measure. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4600
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.QuadricLocalOperator
open QuadricIntegralGroup QuadricIntegralChart QuadricIntegralLift
open QuadricLocalCharts QuadricLocalHaar QuadricLocalBorel QuadricWeilOperator

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "H" => QuadricWeilGroup.GroupFour (LocalField v)

def origin : domain v := ⟨0,funext fun _ => map_zero _⟩

theorem vector_origin : vector v (origin v) = 0 := funext fun _ => map_zero _

theorem vector_valid (t : domain v) : Valid (vector v t) :=
  (domain_valid v t).map (O).subtype

def representative (a : Index v) : H := reduce (O).subtype (rep v a)

def unitBranch (t : domain v) : H := point (vector v t) (vector_valid v t)

theorem unitBranch_origin : unitBranch v (origin v) = 1 := by
  have h (z : Fin 18 → F) (hz : z = 0) (hv : Valid z) : point z hv = 1 := by
    subst z
    exact point_zero
  exact h _ (vector_origin v) _

theorem branch_eq (a : Index v) (t : domain v) :
    branch v a t = representative v a * unitBranch v t := by
  rw [branch,chartMap_val,pair_map]
  rfl

theorem unitBranch_eq (a : Index v) (t : domain v) :
    unitBranch v t = (representative v a)⁻¹ * branch v a t := by
  rw [branch_eq,inv_mul_cancel_left]

theorem branch_openEmbedding (a : Index v) : Topology.IsOpenEmbedding (branch v a) := by
  let : CompactSpace (domain v) := isCompact_iff_compactSpace.mp (domain_clopen v).isClosed.isCompact
  refine ⟨((branch_continuous v a).isClosedEmbedding (branch_injective v a)).isEmbedding,?_⟩
  let b : residues v 1 := ⟨_,(origin v).val,(origin v).property,rfl⟩
  have he : range (branch v a) = Subtype.val '' piece v 1 (a,b) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨chartMap v (a,t),(piece_iff v 1 (a,b) a t).mpr ⟨rfl,?_⟩,rfl⟩
      have ht : t ∈ HigherLocalChartMeasure.fiber v 18 1 (origin v) := by
        exact Set.eq_univ_iff_forall.mp (HigherLocalChartMeasure.fiber_one v 18 (origin v)) t
      exact ht
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨⟨c,t⟩,rfl⟩ := (chartMap_bijective v).2 x
      obtain ⟨rfl,_⟩ := (piece_iff v 1 (a,b) c t).mp hx
      exact ⟨t,rfl⟩
  rw [he]
  exact (QuadricWeilLocal.groupU_open v).isOpenEmbedding_subtypeVal.isOpenMap _ (piece_clopen v 1 (a,b)).isOpen

theorem unitBranch_openEmbedding : Topology.IsOpenEmbedding (unitBranch v) := by
  have he : unitBranch v = (Homeomorph.mulLeft (representative v 1)⁻¹) ∘ branch v 1 :=
    funext (unitBranch_eq v 1)
  rw [he]
  exact (Homeomorph.isOpenEmbedding _).comp (branch_openEmbedding v 1)

theorem unitBranch_mass (S : Set (domain v)) :
    groupHaar v (unitBranch v '' S) = localFieldVectorHaar v 18 (vector v '' S) := by
  have he : unitBranch v '' S = (fun x => representative v 1 * x) ⁻¹' (branch v 1 '' S) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,branch_eq v 1 t⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,by rw [unitBranch_eq v 1,he,inv_mul_cancel_left]⟩
  rw [he,measure_preimage_mul,chart_mass]

theorem unitBranch_comap : (groupHaar v).comap (unitBranch v) = chartMeasure v := by
  ext S _
  rw [(unitBranch_openEmbedding v).measurableEmbedding.comap_apply,chartMeasure,
    (vector_embedding v).comap_apply,unitBranch_mass]

theorem unitBranch_map :
    (chartMeasure v).map (unitBranch v) = (groupHaar v).restrict (range (unitBranch v)) := by
  rw [←unitBranch_comap,(unitBranch_openEmbedding v).measurableEmbedding.map_comap]

theorem unitBranch_act (t : domain v) (x : Fin 20 → F) :
    (WeilPairAction.four F).act (unitBranch v t)⁻¹ x = chartAction (vector v t) x := by
  let g := correct (QuadricIntegralChart.pair (vector v t) (vector_valid v t))
  exact ((WeilPairAction.four F).act_project g x).trans
    (chartAction_eq (vector v t) (vector_valid v t) x).symm

theorem branch_act (a : Index v) (t : domain v) (x : Fin 20 → F) :
    (WeilPairAction.four F).act (branch v a t)⁻¹ x =
      chartAction (vector v t) ((WeilPairAction.four F).act (representative v a)⁻¹ x) := by
  rw [branch_eq,mul_inv_rev,WeilPairAction.Chart.act_mul,unitBranch_act]

end SelmerRank.QuadricLocalOperator
