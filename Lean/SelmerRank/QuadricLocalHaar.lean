import SelmerRank.QuadricLocalCharts
import SelmerRank.HigherWeilCharacter
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! The Haar measure on the local quotient, normalized by the
residue-field order. The cell formula holds for both left and right
translates, including at the places above 2. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
set_option Elab.async false
noncomputable section
open Matrix MeasureTheory NumberField Set
open scoped Classical MatrixGroups NumberField ENNReal NNReal Topology

namespace SelmerRank.QuadricLocalHaar
open QuadricWeilGroup QuadricWeilLocal QuadricLocalCharts
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "G" => GroupFour (LocalField v)
local notation "U" => groupU v

def groupVolume := representationGoodFactor (primeNorm v) 4

theorem groupVolume_pos : 0 < groupVolume v :=
  representationGoodFactor_pos (primeNorm_gt_one v) 4

def integralCompact : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨(U : Set G),groupU_compact v⟩,by
    rw [(groupU_open v).interior_eq]
    exact ⟨1,(U).one_mem⟩⟩

/-- Haar measure on the ambient level-four group with the chart normalization. -/
def groupHaar : Measure G :=
  ENNReal.ofReal (groupVolume v) • Measure.haarMeasure (integralCompact v)

instance groupHaar_isHaar : (groupHaar v).IsHaarMeasure := by
  apply Measure.IsHaarMeasure.smul
  · exact (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
  · exact ENNReal.ofReal_ne_top

theorem groupHaar_U : groupHaar v (U : Set G) = ENNReal.ofReal (groupVolume v) := by
  have h : Measure.haarMeasure (integralCompact v) (U : Set G) = 1 :=
    Measure.haarMeasure_self (K₀:=integralCompact v)
  rw [groupHaar,Measure.smul_apply,h,smul_eq_mul,mul_one]

theorem groupHaar_coset (g : G) :
    groupHaar v ((fun x => g*x) ⁻¹' (U : Set G)) = ENNReal.ofReal (groupVolume v) := by
  rw [measure_preimage_mul,groupHaar_U]

theorem subgroup_preimage (g : U) (S : Set U) :
    Subtype.val '' ((fun x => g*x) ⁻¹' S) =
      (fun x => g.val*x) ⁻¹' (Subtype.val '' S) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,rfl⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨g⁻¹*y,by rw [mem_preimage,mul_inv_cancel_left]; exact hy,by
      change g.val⁻¹*y.val = x
      rw [he,inv_mul_cancel_left]⟩

theorem groupHaar_piece (n : ℕ) (hn : 1 ≤ n) (c : Cell v n) :
    groupHaar v (Subtype.val '' piece v n c) = localFieldVectorHaar v 18 (ballImage v n c.2) := by
  let μ : Measure U := (groupHaar v).comap Subtype.val
  have he (S : Set U) : μ S = groupHaar v (Subtype.val '' S) :=
    (MeasurableEmbedding.subtype_coe (groupU_open v).measurableSet).comap_apply _ _
  let : μ.IsMulLeftInvariant := by
    apply (forall_measure_preimage_mul_iff μ).mp
    intro g S _
    rw [he,he,subgroup_preimage,measure_preimage_mul]
  have hm : μ univ = ENNReal.ofReal (groupVolume v) := by
    rw [he,Set.image_univ,Subtype.range_val,groupHaar_U]
  rw [←he]
  exact piece_mass v μ hm n hn c


theorem character_trivial {L : Type} [Field L] [CharZero L] (χ : GroupFour L →* ℝ≥0)
    (g : GroupFour L) : χ g = 1 := by
  refine HigherWeilCharacter.quotient χ 4 (by decide) ?_ g
  intro x
  let u := GeneralLinearGroup.det x.val.1
  refine ⟨u⁻¹,?_⟩
  change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) (u⁻¹ ^ (-2:ℤ))) = u ^ 4
  rw [GeneralLinearGroup.det_scalar,Fintype.card_fin,_root_.inv_zpow,_root_.zpow_neg,inv_inv]
  rw [show (2:ℤ) = (2:ℕ) from rfl,zpow_natCast,← _root_.pow_mul]

instance groupHaar_right : (groupHaar v).IsMulRightInvariant := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  let : LocallyCompactSpace (G) := (integralCompact v).locallyCompactSpace_of_group
  let : (groupHaar v).Regular := by
    unfold groupHaar
    exact Measure.Regular.smul ENNReal.ofReal_ne_top
  constructor
  intro g
  have hr : ((groupHaar v).map (· * g)).Regular :=
    Measure.Regular.map (Homeomorph.mulRight g)
  have hc : Measure.modularCharacterFun g = 1 := character_trivial Measure.modularCharacter g
  rw [Measure.modularCharacterFun_eq_haarScalarFactor (groupHaar v)] at hc
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular ((groupHaar v).map (· * g)) (groupHaar v),
    hc,one_smul]

theorem groupHaar_right_coset (g : G) :
    groupHaar v ((fun x => x*g) ⁻¹' (U : Set (G))) =
      ENNReal.ofReal (groupVolume v) := by
  rw [measure_preimage_mul_right,groupHaar_U]

theorem groupHaar_right_piece (g : G) (n : ℕ) (hn : 1 ≤ n) (c : Cell v n) :
    groupHaar v ((fun x => x*g) ⁻¹' (Subtype.val '' piece v n c)) =
      localFieldVectorHaar v 18 (ballImage v n c.2) := by
  rw [measure_preimage_mul_right,groupHaar_piece v n hn c]

end SelmerRank.QuadricLocalHaar
