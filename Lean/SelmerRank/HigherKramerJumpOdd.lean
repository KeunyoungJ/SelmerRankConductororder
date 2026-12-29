import SelmerRank.HigherKramerTameInverse

/-! At residue characteristic three, a jump inverted by an
involution is odd. -/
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

theorem swan_three_jump_odd (hv : residueCharacteristic v = 3)
    (σ ρ : I) (h : σ*ρ = ρ*σ⁻¹) (hρ : ρ^2 = 1) (n : ℕ) (hn : 0 < n)
    (hσ : σ.val ∈ localLowerGroup v L n) (hσ' : σ.val ∉ localLowerGroup v L (n+1)) :
    ¬ 2 ∣ n := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  obtain ⟨a,ha⟩ := swan_integral_uniformizer v L π hπ hJ ρ
  have h₁ := swan_tame_inverse v L π hπ hJ σ ρ h n hn hσ hσ' a ha
  have h₂ : τ ρ.val (τ ρ.val π) = π := by
    rw [←swan_integral_mul,←pow_two,hρ]
    rfl
  rw [ha,map_mul,ha] at h₂
  have he : a.val * τ ρ.val a.val = 1 := mul_left_cancel₀ hπ (by rw [←mul_assoc,h₂,mul_one])
  have h₃ : a.val^2 - 1 ∈ M := by
    rw [show a.val^2 - 1 = -(a.val*(τ ρ.val a.val-a.val)) by linear_combination he]
    exact (M).neg_mem (Ideal.mul_mem_left _ _ (by simpa using (local_lower_iff v L 0 _).mp ρ.property a.val))
  intro ht
  obtain ⟨m,rfl⟩ := ht
  have h₄ : a.val^(2*m)-1 ∈ M := by
    rw [pow_mul]
    clear hn hσ hσ' h₁
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,show (a.val^2)^m*a.val^2-1 =
        (a.val^2)^m*(a.val^2-1)+((a.val^2)^m-1) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₃) ih
  have h₅ : (2:B) ∈ M := by
    rw [show (2:B) = a.val^(2*m)+1 - (a.val^(2*m)-1) by ring]
    exact Ideal.sub_mem _ h₁ h₄
  let : Algebra (LocalIntegers v) L := ((algebraMap (LocalField v) L).comp
    (algebraMap (LocalIntegers v) (LocalField v))).toAlgebra
  let C := integralClosure (LocalIntegers v) L
  have hu : IsUnit (2:B) := by
    have h' := (local_prime_unit v 2 (by rw [hv]; decide)).map (algebraMap (LocalIntegers v) C)
    rw [map_natCast] at h'
    exact h'
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at h₅
  exact (mem_maximalIdeal _ |>.mp h₅) hu

end SelmerRank.HigherRecord

