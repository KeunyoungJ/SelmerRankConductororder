import SelmerRank.HigherSwanDivisible
import SelmerRank.InvariantPairBadIdeal

/-! Exact orders of constants and products in the integral closure. -/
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
theorem swan_constant_order (a : ℕ) (ha : a ≠ 0) :
    completionOrder v (algebraMap O F (a:O)) = (coeffOrder v (a:K)).toNat := by
  have h := globalInteger_coeffOrder_nonneg v (a:𝓞 K)
  rw [map_natCast] at h
  rw [map_natCast,←map_natCast (algebraMap K F),completionOrder_algebraMap v (Nat.cast_ne_zero.mpr ha),
    Int.toNat_of_nonneg h]

theorem swan_constant_depth [Normal F L] (a : ℕ) (ha : a ≠ 0) :
    (a:B) ∈ M^(Nat.card I * (coeffOrder v (a:K)).toNat) ∧
      (a:B) ∉ M^(Nat.card I * (coeffOrder v (a:K)).toNat+1) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero O := ⟨fun a b h => Nat.cast_injective (show (a:F) = b by
    rw [←map_natCast (algebraMap O F),←map_natCast (algebraMap O F),h])⟩
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsLocalRing B := swan_local_ring v L
  have h := swan_order_transfer v L (a:O) (Nat.cast_ne_zero.mpr ha) _ (swan_constant_order v a ha)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  dsimp only at h
  rw [map_natCast] at h
  exact h

theorem swan_depth_product (a b : ℕ) (x y : B) (hx : x ∈ M^a) (hx' : x ∉ M^(a+1))
    (hy : y ∈ M^b) (hy' : y ∉ M^(b+1)) : x*y ∉ M^(a+b+1) := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  apply lower_power_product M π hπ hJ _ a b x y hx hx' hy hy'
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  exact (maximalIdeal.isMaximal B).isPrime

omit [FiniteDimensional (LocalField v) L] in
theorem swan_depth_action (σ : I) (a : ℕ) (x : B) :
    τ σ.val x ∈ M^a ↔ x ∈ M^a := by
  have h (g : I) (y : B) (hy : y ∈ M^a) : τ g.val y ∈ M^a := by
    have h' := lower_group_gain M (τ g.val) ((local_lower_iff v L 0 _).mp g.property) a y hy
    rw [zero_add] at h'
    exact (M^a).sub_mem_iff_left hy |>.mp h'
  refine ⟨fun e => ?_,h σ x⟩
  have he := h σ⁻¹ _ e
  rw [←swan_integral_mul,inv_mul_cancel] at he
  exact he


theorem swan_order_three_bound [Normal F L] (σ : I) (hσ : σ^3 = 1)
    (m : ℕ) (hm : σ.val ∈ localLowerGroup v L m) (hm' : σ.val ∉ localLowerGroup v L (m+1)) :
    2*m ≤ Nat.card I * (coeffOrder v (3:K)).toNat := by
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  let y := τ σ.val π - π
  have hy : y ∈ M^(m+1) := (swan_uniformizer_test v L π hJ _ σ.property m).mp hm
  have hy' : y ∉ M^(m+2) := mt (swan_uniformizer_test v L π hJ _ σ.property (m+1)).mpr hm'
  have h := (local_lower_iff v L m _).mp hm
  have h₁ := lower_group_gain M (τ σ.val) h _ y hy
  have h₂ := lower_group_gain M (τ σ.val) h _ _ h₁
  have he : τ σ.val (τ σ.val (τ σ.val π)) = π := by
    rw [←swan_integral_mul,←swan_integral_mul,show σ*σ*σ = σ^3 by rw [pow_succ,pow_two],hσ]
    rfl
  have h₃ : (3:B)*τ σ.val y ∈ M^(m+(m+(m+1))) := by
    convert (M^(m+(m+(m+1)))).neg_mem h₂ using 1
    dsimp only [y]
    rw [map_sub,map_sub,map_sub,map_sub,he]
    ring
  obtain ⟨hc,hc'⟩ := swan_constant_depth v L 3 (by decide)
  have hp := swan_depth_product v L _ _ _ _ hc hc'
    ((swan_depth_action v L σ _ y).mpr hy) (mt (swan_depth_action v L σ _ y).mp hy')
  by_contra he'
  apply hp
  apply Ideal.pow_le_pow_right _ h₃
  push_cast
  omega

end SelmerRank.HigherRecord
