import SelmerRank.CubicWeightPlace

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

theorem cubic_scaled_depth_iff (z : A) (u : K) (r m : ℕ)
    (hz : (z:LocalField v) = 6^r * algebraMap K (LocalField v) u) :
    z ∈ localResidueIdeal v (r*(localNatOrder v 6+m)) ↔
      u = 0 ∨ (r:ℤ)*m ≤ coeffOrder v u := by
  have h6 : localValuation v (6:LocalField v) = residueThreshold (localNatOrder v 6) := by
    have h : (6:A) ≠ 0 := localNatCast_ne_zero v (by decide : (6:ℕ) ≠ 0)
    have he := localNatOrder_val v 6 h
    change localValuation v ((LocalIntegers v).subtype 6) = _ at he
    rwa [map_ofNat] at he
  rw [mem_localResidueIdeal,hz,map_mul,map_pow,h6,residueThreshold_pow,Nat.mul_add,
    ←residueThreshold_mul,mul_le_mul_iff_right₀ (show 0 < residueThreshold (r*localNatOrder v 6) from WithZero.exp_pos)]
  by_cases hu : u = 0
  · simp [hu]
  · rw [localValuation_algebraMap_exp v hu,residueThreshold,WithZero.exp_le_exp]
    simp [hu]

theorem cubic_scaled_invariants_depth_iff (x : Fin 10 → A) (p : Pair K)
    (hx : ternaryCubicExplicitInvariantPair.evalA (cubicLocalVectorModel v x).coordinates =
      6^4 * algebraMap K (LocalField v) p.val.1)
    (hy : ternaryCubicExplicitInvariantPair.evalB (cubicLocalVectorModel v x).coordinates =
      6^6 * algebraMap K (LocalField v) p.val.2) (m : ℕ) :
    ternaryCubicExplicitInvariantPair.localVectorDepth v (localNatOrder v 6+m) x ↔
      (m:ℤ) ≤ contentOrder v p := by
  have hA : (LocalIntegers v).subtype (ternaryCubicExplicitInvariantPair.evalA x) =
      6^4 * algebraMap K (LocalField v) p.val.1 := by
    rw [ternaryCubicExplicitInvariantPair.evalA_map,←hx,cubicLocalVectorModel,
      TernaryCubic.coordinates_ofCoordinates]
    rfl
  have hB : (LocalIntegers v).subtype (ternaryCubicExplicitInvariantPair.evalB x) =
      6^6 * algebraMap K (LocalField v) p.val.2 := by
    rw [ternaryCubicExplicitInvariantPair.evalB_map,←hy,cubicLocalVectorModel,
      TernaryCubic.coordinates_ofCoordinates]
    rfl
  rw [IntegralInvariantDiscriminant.localVectorDepth,cubic_scaled_depth_iff v _ _ 4 m hA,
    cubic_scaled_depth_iff v _ _ 6 m hB]
  by_cases h₁ : p.val.1 = 0
  · have h₂ : p.val.2 ≠ 0 := fun h => p.property (by simp [h₁,h])
    simp [h₁,h₂,contentOrder,weightedOrder]
    omega
  · by_cases h₂ : p.val.2 = 0
    · simp [h₁,h₂,contentOrder,weightedOrder]
      omega
    · simp [h₁,h₂,contentOrder_regular v p h₁ h₂]
      omega

/-- The test really measures content on the unscaled global short pair.
This includes vanishing A or B, and arbitrary wild places. -/
theorem cubicVectorContent_iff (a : IntegralContent K) (x : Fin 10 → A) (p : Pair K)
    (hx : ternaryCubicExplicitInvariantPair.evalA (cubicLocalVectorModel v x).coordinates =
      6^4 * algebraMap K (LocalField v) p.val.1)
    (hy : ternaryCubicExplicitInvariantPair.evalB (cubicLocalVectorModel v x).coordinates =
      6^6 * algebraMap K (LocalField v) p.val.2) :
    cubicVectorContent v a x ↔ contentOrder v p = contentAt a v := by
  dsimp only [cubicVectorContent]
  rw [Nat.add_assoc,cubic_scaled_invariants_depth_iff v x p hx hy,
    cubic_scaled_invariants_depth_iff v x p hx hy]
  have h := contentAt_nonneg a v
  omega

end SelmerRank
