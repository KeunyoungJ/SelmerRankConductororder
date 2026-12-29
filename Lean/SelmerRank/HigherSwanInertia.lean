import SelmerRank.HigherSwanDenominator
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! The order of the zeroth lower group is the ramification index for the
finite Galois division field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v
local notation "O" => LocalIntegers v
local notation "G" => (L ≃ₐ[LocalField v] L)

theorem swan_inertia_index [Normal F L] :
    letI : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
    letI : IsLocalRing (integralClosure O L) := swan_local_ring v L
    (maximalIdeal (integralClosure O L)).ramificationIdx (LocalIntegers v) = Nat.card (I) := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : IsGalois F L := ⟨⟩
  let C := integralClosure O L
  let : IsLocalRing C := swan_local_ring v L
  let : IsDiscreteValuationRing C := swan_dvr v L
  let : Module.Finite O C := IsIntegralClosure.finite O F L C
  let : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension O F L C
  let : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective O C).mpr (fun a b e =>
    Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val e)))
  let : Algebra.IsIntegral O C := inferInstanceAs (Algebra.IsIntegral O (integralClosure O L))
  let : IsLocalHom (algebraMap O C) := Algebra.IsIntegral.isLocalHom O C
  let : SMulCommClass G O L := ⟨fun σ a x => by
    change σ (a • x) = a • σ x
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    exact congrArg (· * σ x) ((σ.restrictScalars O).commutes a)⟩
  let : MulSemiringAction G C := inferInstanceAs (MulSemiringAction G (integralClosure O L))
  let : SMulDistribClass G C L := ⟨fun σ x y => by
    change σ (x.val*y) = (σ x.val)*σ y
    exact map_mul _ _ _⟩
  let : IsGaloisGroup G O C := IsGaloisGroup.of_isFractionRing G O C F L
  let p := maximalIdeal O
  let P := maximalIdeal C
  let : P.LiesOver p := inferInstanceAs ((maximalIdeal C).LiesOver (maximalIdeal O))
  let : Finite (O ⧸ p) := inferInstanceAs (Finite (LocalResidue v))
  let : Finite p.ResidueField := Finite.of_surjective (algebraMap (O ⧸ p) p.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField p).2
  let : PerfectField p.ResidueField := inferInstance
  let : Algebra.HasSeparableResidueFieldsAt O C p := inferInstance
  let : Module.IsTorsionFree O C := (Module.isTorsionFree_iff_faithfulSMul (R:=O) («A»:=C)).mpr ‹_›
  let : Module.Flat O C := (IsDedekindDomain.flat_iff_torsion_eq_bot).mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp ‹_›)
  have h := Ideal.card_inertia_eq_ramificationIdxIn («G»:=G) p P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G] at h
  refine h.symm.trans (Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_))
  let : IsLocalRing B := swan_local_ring v L
  rw [Ideal.mem_inertia,show σ ∈ (I) ↔ σ ∈ localLowerGroup v L 0 from Iff.rfl,
    local_lower_iff,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,zero_add,pow_one]
  exact Iff.rfl


theorem swan_map_maximal {R S : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsDedekindDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Module.IsTorsionFree R S] [IsLocalHom (algebraMap R S)]
    (h : maximalIdeal R ≠ ⊥) :
    (maximalIdeal R).map (algebraMap R S) = (maximalIdeal S)^((maximalIdeal S).ramificationIdx R) := by
  rw [Ideal.map_algebraMap_eq_finsetProd_pow h]
  have he : (maximalIdeal R).primesOver S = {maximalIdeal S} := by
    ext P
    constructor
    · intro hP
      exact Set.mem_singleton_iff.mpr (eq_maximalIdeal (Ideal.isMaximal_of_mem_primesOver hP))
    · rintro rfl
      exact ⟨inferInstance,inferInstance⟩
  rw [show ((maximalIdeal R).primesOver S).toFinset = {maximalIdeal S} by ext P; simp [he]]
  simp

theorem swan_base_power [Normal F L] :
    letI : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
    letI : IsLocalRing (integralClosure O L) := swan_local_ring v L
    (maximalIdeal O).map (algebraMap O (integralClosure O L)) =
      (maximalIdeal (integralClosure O L)) ^ Nat.card (I) := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let C := integralClosure O L
  let : IsLocalRing C := swan_local_ring v L
  let : IsDedekindDomain C := integralClosure.isDedekindDomain O F L
  let : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective O C).mpr (fun a b e =>
    Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val e)))
  let : Algebra.IsIntegral O C := inferInstanceAs (Algebra.IsIntegral O (integralClosure O L))
  let : IsLocalHom (algebraMap O C) := Algebra.IsIntegral.isLocalHom O C
  let : Module.IsTorsionFree O C := (Module.isTorsionFree_iff_faithfulSMul (R:=O) («A»:=C)).mpr ‹_›
  exact (swan_map_maximal (R:=O) (S:=C) (IsDiscreteValuationRing.not_a_field O)).trans
    (congrArg (fun (n : ℕ) => (maximalIdeal C)^n) (swan_inertia_index v L))

end SelmerRank.HigherRecord
