import SelmerRank.HigherPfaffianUnitValuation
import SelmerRank.HigherSwanIntegral
import SelmerRank.HigherSwanGain
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Valuation.Integral

/-! The integral closure in any finite subextension of the algebraic closure of the completion is a discrete valuation ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
attribute [local instance] inertiaNormedField inertiaNormedAlgebra inertiaUltra unit_extension
local notation "E" => AlgebraicClosure (LocalField v)
local notation "g" => NormedField.valuation (K:=E)
local notation "V" => Valuation.valuationSubring (NormedField.valuation (K:=E))
variable (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
local notation "B" => localExtensionIntegers v L

theorem swan_integral_iff (x : L) : x ∈ B ↔ g x.val ≤ 1 := by
  let : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A V := Valuation.HasExtension.instAlgebra_valuationSubring (Valued.v (R:=F)) g
  let : IsScalarTower A V E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq' rfl
  have e : IsIntegral A x ↔ IsIntegral A x.val :=
    (isIntegral_algebraMap_iff («B»:=E)).symm
  change IsIntegral A x ↔ _
  rw [e]
  constructor
  · exact fun h => (Valuation.valuationSubring.integers g).isIntegral_iff_v_le_one.mp (h.tower_top («A»:=V))
  · intro h
    let : Algebra.IsIntegral A V := unit_integral v
    exact (Algebra.IsIntegral.isIntegral (R:=A) (⟨x.val,h⟩ : V)).map (IsScalarTower.toAlgHom A V E)

theorem swan_local_ring : IsLocalRing B := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  have hx : g x.val.val ≤ 1 := (swan_integral_iff v L _).mp x.property
  have hu (a : B) (ha : 1 ≤ g a.val.val) : IsUnit a := by
    have hn : a.val ≠ 0 := fun e => by rw [e,IntermediateField.coe_zero,map_zero] at ha; exact one_pos.not_ge ha
    refine ⟨⟨a,⟨a.val⁻¹,(swan_integral_iff v L _).mpr ?_⟩,Subtype.ext (mul_inv_cancel₀ hn),
      Subtype.ext (inv_mul_cancel₀ hn)⟩,rfl⟩
    rw [IntermediateField.coe_inv,map_inv₀]
    exact inv_le_one_of_one_le₀ ha
  rcases le_or_gt 1 (g x.val.val) with h|h
  · exact Or.inl (hu _ h)
  right
  apply hu
  change 1 ≤ g (1 - x.val.val)
  rw [sub_eq_add_neg,(g).map_add_eq_of_lt_left (by rw [(g).map_neg,map_one]; exact h),map_one]


theorem swan_dvr [FiniteDimensional F L] : IsDiscreteValuationRing B := by
  let : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let C := integralClosure A L
  let : IsLocalRing C := swan_local_ring v L
  let : IsNoetherianRing C := local_integral_noetherian v L
  have hd : IsDedekindDomain C := integralClosure.isDedekindDomain A F L
  have hn : ¬IsField C := fun h => IsDiscreteValuationRing.not_isField A
    (isField_of_isIntegral_of_isField (show Function.Injective (algebraMap A C) from fun a b e =>
      Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val e))) h)
  exact ((IsDiscreteValuationRing.TFAE C hn).out 1 3).mpr hd

theorem swan_uniformizer [FiniteDimensional F L] :
    ∃ π : B, π ≠ 0 ∧ (Ideal.jacobson (⊥ : Ideal B)) = Ideal.span {π} := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  exact ⟨π,hπ.ne_zero,(IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).trans hπ.maximalIdeal_eq⟩

end SelmerRank.HigherRecord
