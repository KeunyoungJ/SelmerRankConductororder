import SelmerRank.HigherLocalChartMeasure
import SelmerRank.PfaffianLocalHaar

/-! The normalized local Haar measure in the actual level-five quotient.
Its restriction to the integral compact is the sum of the pushforwards
of the additive chart measure, including at places above five. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4400
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank.PfaffianLocalBorel
open PfaffianIntegralLift PfaffianLocalCharts PfaffianLocalHaar HigherLocalChartMeasure
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "H" => PfaffianWeilGroup.GroupFive (LocalField v)

def branch (a : Index v) (t : domain v) : H := (chartMap v (a,t)).val

def vector (t : domain v) : Fin 48 → F := castVec v t.val

theorem branch_continuous (a : Index v) : Continuous (branch v a) :=
  continuous_subtype_val.comp (chartMap_continuous v a)

theorem branch_injective (a : Index v) : Function.Injective (branch v a) :=
  fun _ _ he => (Prod.mk.inj ((chartMap_bijective v).1 (Subtype.ext he))).2

theorem vector_continuous : Continuous (vector v) :=
  (castVec_openEmbedding v).continuous.comp continuous_subtype_val

theorem vector_injective : Function.Injective (vector v) :=
  (castVec_openEmbedding v).injective.comp Subtype.val_injective

theorem vector_range : range (vector v) = D v := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

theorem branch_embedding (a : Index v) : MeasurableEmbedding (branch v a) := by
  let : CompactSpace (domain v) := isCompact_iff_compactSpace.mp (domain_clopen v).isClosed.isCompact
  exact ((branch_continuous v a).isClosedEmbedding (branch_injective v a)).measurableEmbedding

theorem vector_embedding : MeasurableEmbedding (vector v) := by
  let : CompactSpace (domain v) := isCompact_iff_compactSpace.mp (domain_clopen v).isClosed.isCompact
  exact ((vector_continuous v).isClosedEmbedding (vector_injective v)).measurableEmbedding

def chartMeasure := (localFieldVectorHaar v 48).comap (vector v)

theorem chart_comap_eq (a : Index v) : (groupHaar v).comap (branch v a) = chartMeasure v := by
  apply chart_comap v 48 _ _ (branch_continuous v a) (branch_injective v a) _
    (vector_continuous v) (vector_injective v)
  intro n hn x
  let b : residues v n := ⟨_,x.val,x.property,rfl⟩
  have he : branch v a '' HigherLocalChartMeasure.fiber v 48 n x = Subtype.val '' piece v n (a,b) := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨chartMap v (a,t),(piece_iff v n (a,b) a t).mpr ⟨rfl,ht⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨⟨c,t⟩,rfl⟩ := (chartMap_bijective v).2 u
      obtain ⟨rfl,ht⟩ := (piece_iff v n (a,b) c t).mp hu
      exact ⟨t,ht,rfl⟩
  have hv : vector v '' HigherLocalChartMeasure.fiber v 48 n x = ballImage v n b := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.val,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ball_subset v n hn b ht⟩,ht,rfl⟩
  exact (congrArg (groupHaar v) he).trans ((groupHaar_piece v n hn (a,b)).trans
    (congrArg (localFieldVectorHaar v 48) hv.symm))

theorem chart_mass (a : Index v) (S : Set (domain v)) :
    groupHaar v (branch v a '' S) = localFieldVectorHaar v 48 (vector v '' S) := by
  rw [← (branch_embedding v a).comap_apply,← (vector_embedding v).comap_apply,
    chart_comap_eq,chartMeasure]

theorem chart_right_mass (a : Index v) (g : H) (S : Set (domain v)) :
    groupHaar v ((fun x => x*g) ⁻¹' (branch v a '' S)) =
      localFieldVectorHaar v 48 (vector v '' S) := by
  rw [measure_preimage_mul_right,chart_mass]

theorem vector_map : (chartMeasure v).map (vector v) = (localFieldVectorHaar v 48).restrict (D v) := by
  rw [chartMeasure,(vector_embedding v).map_comap,vector_range]

theorem branch_map (a : Index v) :
    (chartMeasure v).map (branch v a) = (groupHaar v).restrict (range (branch v a)) := by
  rw [← chart_comap_eq v a,(branch_embedding v a).map_comap]

theorem branch_partition :
    (⋃ a : Index v, range (branch v a)) = (U v : Set H) ∧
      Pairwise (Function.onFun Disjoint (fun a => range (branch v a))) := by
  constructor
  · ext y
    constructor
    · intro hy
      obtain ⟨a,t,rfl⟩ := mem_iUnion.mp hy
      exact (chartMap v (a,t)).property
    · intro hy
      obtain ⟨⟨a,t⟩,he⟩ := (chartMap_bijective v).2 ⟨y,hy⟩
      exact mem_iUnion.mpr ⟨a,t,congrArg Subtype.val he⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    exact hab (Prod.mk.inj ((chartMap_bijective v).1 (Subtype.ext he))).1.symm

theorem groupHaar_restrict :
    (groupHaar v).restrict (U v : Set H) =
      Measure.sum (fun a : Index v => (chartMeasure v).map (branch v a)) := by
  obtain ⟨hu,hp⟩ := branch_partition v
  simp_rw [branch_map]
  rw [←hu,Measure.restrict_iUnion hp (fun a => (branch_embedding v a).measurableSet_range)]

end SelmerRank.PfaffianLocalBorel
