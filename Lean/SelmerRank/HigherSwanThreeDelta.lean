import SelmerRank.HigherSwanGap

/-! The three differences between conjugate roots all satisfy the same depth estimate. -/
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
theorem swan_three_conjugates (σ : I) (hσ : σ^3 = 1) (x : B)
    (hn : σ.val x.val ≠ x.val) (k : ℕ) (hx : τ σ.val x - x ∈ M^k) :
    let y := τ σ.val x
    let z := τ σ.val y
    z.val ≠ x.val ∧ y.val ≠ z.val ∧ z-x ∈ M^k ∧ y-z ∈ M^k := by
  let y := τ σ.val x
  let z := τ σ.val y
  have he : τ σ.val z = x := by
    dsimp only [z,y]
    rw [←swan_integral_mul,←swan_integral_mul,show σ*σ*σ = σ^3 by rw [pow_succ,pow_two],hσ]
    rfl
  have h : z-y ∈ M^k := by
    have hd := (swan_depth_action v L σ k _).mpr hx
    rw [map_sub] at hd
    exact hd
  have h₁ : z.val ≠ x.val := by
    intro e
    apply hn
    exact congrArg Subtype.val ((congrArg (τ σ.val) (Subtype.ext e.symm : x = z)).trans he)
  have h₂ : y.val ≠ z.val := by
    intro e
    apply h₁
    exact congrArg Subtype.val ((congrArg (τ σ.val) (Subtype.ext e : y = z)).trans he)
  exact ⟨h₁,h₂,by rw [←sub_add_sub_cancel z y x]; exact Ideal.add_mem _ h hx,by rw [←neg_sub]; exact (M^k).neg_mem h⟩


omit [FiniteDimensional (LocalField v) L] in
theorem swan_three_delta (W : WeierstrassCurve F) (σ : I) (hσ : σ^3 = 1)
    (x : B) (hn : σ.val x.val ≠ x.val) (hr : swanShiftT (W⁄L) x.val = 0)
    (k : ℕ) (hx : τ σ.val x - x ∈ M^k) :
    ∃ d : B, d.val = (W⁄L).Δ ∧ d ∈ M^(6*k) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let y := τ σ.val x
  let z := τ σ.val y
  have h (a : B) (ha : swanShiftT (W⁄L) a.val = 0) :
      swanShiftT (W⁄L) (τ σ.val a).val = 0 := by
    have e := congrArg σ.val ha
    simp only [swanShiftT,baseChange,map_b₂,map_b₄,map_b₆,map_mul,map_pow,map_add,
      map_ofNat,map_zero,AlgEquiv.commutes] at e ⊢
    exact e
  obtain ⟨h₁,h₂,h₃,h₄⟩ := swan_three_conjugates v L σ hσ x hn k hx
  refine ⟨16*((y-x)*(z-x)*(y-z))^2,?_,?_⟩
  · rw [swan_three_discriminant (W⁄L) x.val y.val z.val hr (h x hr) (h y (h x hr)) hn h₁ h₂]
    change (16:B).val * ((y.val-x.val)*(z.val-x.val)*(y.val-z.val))^2 = _
    rw [show (16:B).val = (16:L) from map_ofNat (Subring.subtype (localExtensionIntegers v L)) 16]
  · have h₅ : (y-x)*(z-x)*(y-z) ∈ M^(k+k+k) := by
      rw [pow_add,pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hx h₃) h₄
    rw [show 6*k = (k+k+k)+(k+k+k) by omega,pow_add,pow_two]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₅ h₅)


theorem swan_integral_delta_order [Normal F L] (W : WeierstrassCurve F)
    (hW : W.IsIntegral O) (hΔ : W.Δ ≠ 0) (n : ℕ)
    (d : B) (hd : d.val = (W⁄L).Δ) (hm : d ∈ M^n) :
    (n:ℤ) ≤ (Nat.card I:ℤ) * completionOrder v W.Δ := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsLocalRing B := swan_local_ring v L
  let := hW
  let V := W.integralModel O
  have he : algebraMap O F V.Δ = W.Δ := integralModel_Δ_eq O W
  have hn : V.Δ ≠ 0 := fun h => hΔ (by rw [←he,h,map_zero])
  have h₀ : 0 ≤ completionOrder v W.Δ := by
    rw [←he]
    exact (swan_base_depth v V.Δ hn 0).mp (by simp)
  have h := swan_order_transfer v L V.Δ hn (completionOrder v W.Δ).toNat
    (by rw [he,Int.toNat_of_nonneg h₀])
  have hx : d = algebraMap O (integralClosure O L) V.Δ := by
    apply Subtype.ext
    rw [hd,baseChange,map_Δ]
    change algebraMap F L W.Δ = algebraMap F L (algebraMap O F V.Δ)
    rw [he]
  rw [hx,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hm
  have hn' : n ≤ Nat.card I * (completionOrder v W.Δ).toNat := by
    by_contra hh
    exact h.2 (Ideal.pow_le_pow_right (by omega) hm)
  calc
      _ ≤ ((Nat.card I * (completionOrder v W.Δ).toNat : ℕ):ℤ) := by exact_mod_cast hn'
      _ = _ := by rw [Nat.cast_mul,Int.toNat_of_nonneg h₀]

end SelmerRank.HigherRecord
