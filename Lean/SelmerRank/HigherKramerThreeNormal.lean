import SelmerRank.HigherSwanThreeOrbit
import SelmerRank.HigherSwanTameFactor

/-! The zeroth group is invariant under the full Galois group, and in
residue characteristic three its elements of order three are wild. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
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

omit [FiniteDimensional (LocalField v) L] in
theorem swan_inertia_normal (σ : I) (g : L ≃ₐ[F] L) :
    g*σ.val*g⁻¹ ∈ localLowerGroup v L 0 := by
  let : IsLocalRing B := swan_local_ring v L
  rw [local_lower_iff]
  intro x
  let y := τ g⁻¹ x
  have hz : τ g y = x := by
    apply Subtype.ext
    exact g.apply_symm_apply _
  have h := (local_lower_iff v L 0 _).mp σ.property y
  rw [zero_add,pow_one,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at h ⊢
  have h' : τ g (τ σ.val y - y) ∈ maximalIdeal B := by
    rw [mem_maximalIdeal] at h ⊢
    intro e
    apply h
    have hu := e.map (τ g⁻¹)
    rw [show τ g⁻¹ (τ g (τ σ.val y-y)) = τ σ.val y-y from Subtype.ext (g.symm_apply_apply _)] at hu
    exact hu
  rw [map_sub,hz] at h'
  exact h'

theorem swan_three_wild (hv : residueCharacteristic v = 3) (σ : I) (hσ : σ^3 = 1) :
    σ.val ∈ localLowerGroup v L 1 := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  obtain ⟨a,ha⟩ := swan_integral_uniformizer v L π hπ hJ σ
  have h := swan_tame_cube v L π hπ σ hσ a ha
  have h₃ : (3:B) ∈ M := by
    let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
    let C := integralClosure O L
    let : IsLocalRing C := swan_local_ring v L
    have hu : (3:O) ∈ maximalIdeal O := by
      rw [←residue_eq_zero_iff,map_ofNat]
      exact_mod_cast (ringChar.spec (LocalResidue v) 3).mpr
        (show residueCharacteristic v ∣ 3 by rw [hv])
    have hu' := Ideal.mem_map_of_mem (algebraMap O C) hu
    rw [map_ofNat] at hu'
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    let : Algebra.IsIntegral O C := inferInstanceAs (Algebra.IsIntegral O (integralClosure O L))
    let : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective O C).mpr (fun a b e =>
      Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val e)))
    let : IsLocalHom (algebraMap O C) := Algebra.IsIntegral.isLocalHom O C
    exact map_maximalIdeal_le (algebraMap O C) hu'
  have ht : a.val - 1 ∈ M := by
    have hx : (a.val - 1)^3 ∈ M := by
      rw [show (a.val - 1)^3 = (a.val^3-1)+3*(a.val-a.val^2) by ring]
      exact Ideal.add_mem _ h (Ideal.mul_mem_right _ _ h₃)
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hx ⊢
    exact (maximalIdeal.isMaximal B).isPrime.mem_of_pow_mem 3 hx
  apply (swan_uniformizer_test v L π hJ _ σ.property 1).mpr
  rw [ha,show π*a.val - π = π*(a.val-1) by ring,pow_two]
  exact Ideal.mul_mem_mul (by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)) ht

end SelmerRank.HigherRecord

