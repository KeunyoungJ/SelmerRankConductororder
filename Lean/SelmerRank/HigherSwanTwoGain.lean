import SelmerRank.HigherSwanFixedGain

/-! Bounds for the jumps of an involution and its square roots. -/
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
local notation "E" => (Nat.card I * Int.toNat (coeffOrder v (2:K)))

theorem swan_two_depth [Normal F L] : (2:B) ∈ M^E ∧ (2:B) ∉ M^(E+1) := by
  simpa using swan_constant_depth v L 2 (by decide)

theorem swan_anti_bound [Normal F L] (σ : I) (y : B) (hy : y ≠ 0)
    (he : τ σ.val y = -y) (d : ℕ)
    (hd : ∀ r, y ∈ M^r → τ σ.val y-y ∈ M^(r+d)) : d ≤ E := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  obtain ⟨r,hr,hr'⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) y hy
  rw [←hM] at hr hr'
  have h := hd r hr
  rw [he,show -y-y = -(2*y) by ring] at h
  have ht := (M^(r+d)).neg_mem h
  rw [neg_neg] at ht
  obtain ⟨h₂,h₂'⟩ := swan_two_depth v L
  by_contra e
  exact swan_depth_product v L _ _ _ _ h₂ h₂' hr hr'
    (Ideal.pow_le_pow_right (by omega) ht)

theorem swan_involution_bound [Normal F L] (z : I) (hz : z^2 = 1) (hz' : z ≠ 1)
    (n : ℕ) (h : z.val ∈ localLowerGroup v L n) : n ≤ E := by
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  let y := τ z.val π - π
  have hy : y ≠ 0 := fun e => hz' (swan_uniformizer_injective v L π hJ (sub_eq_zero.mp e))
  have he : τ z.val y = -y := by
    dsimp only [y]
    rw [map_sub,←swan_integral_mul,←pow_two,hz,neg_sub]
    rfl
  exact swan_anti_bound v L z y hy he n fun r hr =>
    (by rw [add_comm]; exact lower_group_gain M (τ z.val) ((local_lower_iff v L n _).mp h) r y hr)


theorem swan_square_bound [Normal F L] (σ z : I) (hσ : σ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1)
    (m n : ℕ) (hm : σ.val ∈ localLowerGroup v L m) (hn : z.val ∈ localLowerGroup v L n)
    (hn' : z.val ∉ localLowerGroup v L (n+1)) : 2*m ≤ n := by
  have he := swan_involution_bound v L z hz hz' n hn
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  let y := τ σ.val π - π
  have hy : y ∈ M^(m+1) := (swan_uniformizer_test v L π hJ _ σ.property m).mp hm
  have h₁ := lower_group_gain M (τ σ.val) ((local_lower_iff v L m _).mp hm) _ y hy
  have h₂ : τ z.val π - π = (τ σ.val y-y) + 2*y := by
    dsimp only [y]
    rw [map_sub,←swan_integral_mul,←pow_two,hσ]
    ring
  have h₃ : τ z.val π - π ∉ M^(n+2) := mt (swan_uniformizer_test v L π hJ _ z.property (n+1)).mpr hn'
  by_contra h
  apply h₃
  rw [h₂]
  apply Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) h₁)
  apply Ideal.pow_le_pow_right (show n+2 ≤ E+(m+1) by omega)
  rw [pow_add]
  exact Ideal.mul_mem_mul (swan_two_depth v L).1 hy

theorem swan_gain_two (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (σ z : I) (hσ : σ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1)
    (m : ℕ) (hm : σ.val ∈ localLowerGroup v L m)
    (r : ℕ) (y : B) (hy : y ∈ M^r) (hy' : τ z.val y = y) :
    τ σ.val y - y ∈ M^(r+2*m) := by
  let s : Finset I := {1,z}
  have hs : s.card = 2 := Finset.card_pair (Ne.symm hz')
  let P := ∏ i ∈ s, τ i.val π
  obtain ⟨hp,hspan⟩ := swan_fixed_span v L π hπ hJ s
  have hP : ∀ i ∈ s, τ i.val P = P := by
    intro i hi
    rcases Finset.mem_insert.mp hi with e | e
    · subst i
      rfl
    rw [Finset.mem_singleton.mp e]
    unfold P s
    rw [Finset.prod_pair (Ne.symm hz'),map_mul,←swan_integral_mul,mul_one,←swan_integral_mul,←pow_two,hz]
    exact mul_comm _ _
  have hd : (∏ i ∈ s, (τ σ.val π - τ i.val π)) ∈ M^(s.card+2*m) := by
    rw [hs,show 2+2*m = (m+1)+(m+1) by omega,pow_add]
    unfold s
    rw [Finset.prod_pair (Ne.symm hz')]
    have h := (local_lower_iff v L m _).mp hm
    apply Ideal.mul_mem_mul (h π)
    rw [←hσ,pow_two,swan_integral_mul,←neg_sub]
    exact (M^(m+1)).neg_mem (h _)
  apply swan_fixed_gain v L π hπ hJ s (by omega) P hp hspan hP σ _ hd _ y hy
  intro i hi
  rcases Finset.mem_insert.mp hi with e | e
  · subst i
    rfl
  rw [Finset.mem_singleton.mp e]
  exact hy'

end SelmerRank.HigherRecord
