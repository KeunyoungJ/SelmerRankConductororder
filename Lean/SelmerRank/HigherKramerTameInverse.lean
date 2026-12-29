import SelmerRank.HigherSwanTameFactor
import SelmerRank.HigherSwanConstant

/-! If an inertia element conjugates a positive jump to its inverse,
its scalar on the leading term of that jump is minus one. -/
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

theorem swan_tame_inverse (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (σ ρ : I) (h : σ * ρ = ρ * σ⁻¹) (n : ℕ) (hn : 0 < n)
    (hσ : σ.val ∈ localLowerGroup v L n)
    (hσ' : σ.val ∉ localLowerGroup v L (n+1))
    (a : Bˣ) (ha : τ ρ.val π = π*a.val) : a.val^n + 1 ∈ M := by
  have h₁ := (swan_uniformizer_test v L π hJ _ σ.property n).mp hσ
  have h₂ := mt (swan_uniformizer_test v L π hJ _ σ.property (n+1)).mpr hσ'
  obtain ⟨u,hu,hu₁,hu₂⟩ := lower_jump_parameter M (τ σ.val) π hπ hJ n h₁ h₂
  obtain ⟨b,hb,hb'⟩ := lower_power_exact M π hJ n u hu₁ hu₂
  let y := τ (σ⁻¹).val u
  have h₃ : y-u ∈ M^(n+1) := by
    have hh := lower_group_gain M (τ (σ⁻¹).val) ((local_lower_iff v L n _).mp
      ((lowerSubgroup v L n).inv_mem hσ)) n u hu₁
    exact Ideal.pow_le_pow_right (by omega : n+1 ≤ n+n) hh
  have h₄ : τ (σ⁻¹).val π * (1+y) = π := by
    unfold y
    rw [←map_one (τ (σ⁻¹).val),←map_add,←map_mul,←hu,←swan_integral_mul,inv_mul_cancel]
    rfl
  have h₅ := congrArg (fun x : I => τ x.val π) h
  change τ σ.val (τ ρ.val π) = τ ρ.val (τ (σ⁻¹).val π) at h₅
  have h₆ : τ σ.val (τ ρ.val π) * (1+τ ρ.val y) = τ ρ.val π := by
    rw [h₅,←map_one (τ ρ.val),←map_add,←map_mul,h₄]
  have h₇ : τ σ.val a.val - a.val ∈ M^(n+1) := (local_lower_iff v L n _).mp hσ a.val
  have h₈ : a.val*(u+τ ρ.val u) ∈ M^(n+1) := by
    have hτ : τ ρ.val y-τ ρ.val u ∈ M^(n+1) := by
      rw [←map_sub,swan_depth_action]
      exact h₃
    have hτ' : τ ρ.val y ∈ M^n := (swan_depth_action v L ρ n _).mpr
      ((M^n).sub_mem_iff_left hu₁ |>.mp (Ideal.pow_le_pow_right (Nat.le_succ _) h₃))
    have hτ'' : u * τ ρ.val y ∈ M^(n+1) := Ideal.pow_le_pow_right (by omega : n+1 ≤ n+n)
      (by rw [pow_add]; exact Ideal.mul_mem_mul hu₁ hτ')
    rw [ha,map_mul,hu] at h₆
    have hh := mul_left_cancel₀ hπ (show π*((1+u)*τ σ.val a.val*(1+τ ρ.val y)) =
        π*a.val by simpa only [mul_assoc] using h₆)
    rw [show a.val*(u+τ ρ.val u) = -(1+u)*(1+τ ρ.val y)*(τ σ.val a.val-a.val) -
      a.val*(u*τ ρ.val y) - a.val*(τ ρ.val y-τ ρ.val u) by linear_combination hh]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h₇)
      (Ideal.mul_mem_left _ _ hτ'')) (Ideal.mul_mem_left _ _ hτ)
  rw [hb,map_mul,map_pow,ha,mul_pow,show a.val*(π^n*b+π^n*a.val^n*τ ρ.val b) =
    π^n*(a.val*(b+a.val^n*τ ρ.val b)) by ring] at h₈
  have hx : a.val*(b+a.val^n*τ ρ.val b) ∈ M := by
    by_contra hn'
    exact lower_power_nonzero M π hπ hJ n _ hn' h₈
  let : IsDiscreteValuationRing B := swan_dvr v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  have hp : (M).IsPrime := hM.symm ▸ (maximalIdeal.isMaximal B).isPrime
  have he : b+a.val^n*τ ρ.val b ∈ M := (hp.mem_or_mem hx).resolve_left
    (fun e => (mem_maximalIdeal _ |>.mp (hM ▸ e)) a.isUnit)
  have hz : τ ρ.val b-b ∈ M := by simpa using (local_lower_iff v L 0 _).mp ρ.property b
  have hy : (a.val^n+1)*b ∈ M := by
    rw [show (a.val^n+1)*b = (b+a.val^n*τ ρ.val b)-a.val^n*(τ ρ.val b-b) by ring]
    exact Ideal.sub_mem _ he (Ideal.mul_mem_left _ _ hz)
  exact (hp.mem_or_mem hy).resolve_right hb'

end SelmerRank.HigherRecord

