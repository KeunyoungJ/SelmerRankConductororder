import SelmerRank.HigherSwanConstant
import SelmerRank.HigherSwanThreeDelta

/-! Outside inertia, a discriminant square root has integral half-order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L] [Normal (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v
local notation "O" => LocalIntegers v

theorem swan_trivial_depth_parity
    (W : WeierstrassCurve F) (hW : W.IsIntegral O) (hd : W.Δ ≠ 0)
    (z : B) (hz : z.val^2 = (W⁄L).Δ) :
    Nat.card I = 1 → 2 ∣ completionOrder v W.Δ := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure O L
  let : IsDiscreteValuationRing B := swan_dvr v L
  let : IsDiscreteValuationRing C := swan_dvr v L
  let := hW
  let V := W.integralModel O
  have he : algebraMap O F V.Δ = W.Δ := integralModel_Δ_eq O W
  have hn : V.Δ ≠ 0 := fun h => hd (by rw [←he,h,map_zero])
  have h₀ : 0 ≤ completionOrder v W.Δ := by
    rw [←he]
    exact (swan_base_depth v V.Δ hn 0).mp (by simp)
  let n := (completionOrder v W.Δ).toNat
  have h := swan_order_transfer v L V.Δ hn n (by rw [he,Int.toNat_of_nonneg h₀])
  have hx : z^2 = (algebraMap O C V.Δ : B) := by
    apply Subtype.ext
    change z.val^2 = (algebraMap O C V.Δ).val
    rw [hz,baseChange,map_Δ]
    change algebraMap F L W.Δ = algebraMap F L (algebraMap O F V.Δ)
    rw [he]
  have hzn : z ≠ 0 := by
    intro e
    rw [e,show (0:B).val = 0 from rfl,zero_pow (by decide),baseChange,map_Δ] at hz
    exact hd ((map_eq_zero _).mp hz.symm)
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  obtain ⟨k,hk,hk'⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) z hzn
  rw [←hM] at hk hk'
  have h₂ : z^2 ∈ M^(k+k) := by rw [pow_two,pow_add]; exact Ideal.mul_mem_mul hk hk
  have h₂' : z^2 ∉ M^(k+k+1) := by rw [pow_two]; exact swan_depth_product v L _ _ _ _ hk hk' hk hk'
  have h₃ : k+k = Nat.card I*n := by
    have h₂a := hx ▸ h₂
    have h₂b := hx ▸ h₂'
    rw [hM] at h₂a h₂b
    apply le_antisymm
    · by_contra e
      exact h.2 (Ideal.pow_le_pow_right (by omega) h₂a)
    · by_contra e
      exact h₂b (Ideal.pow_le_pow_right (by omega) h.1)
  have hn' : (n:ℤ) = completionOrder v W.Δ := Int.toNat_of_nonneg h₀
  intro hc
  rw [hc] at h₃
  omega

end SelmerRank.HigherRecord

