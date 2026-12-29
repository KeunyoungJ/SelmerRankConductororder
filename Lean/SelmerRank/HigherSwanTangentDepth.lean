import SelmerRank.HigherSwanUniqueDepth

/-! The tangent displacement is at least as deep as the square of the vertical derivative. -/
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
theorem swan_tangent_depth (W : WeierstrassCurve B) (x y a b : B)
    (h : W.toAffine.Equation x y) (h' : W.toAffine.Equation a b) (hr : W.Ψ₃.eval x = 0)
    (r : ℕ) (hu : a-x ∈ M^r) (ht : swanShiftT W x ∈ M^(3*r))
    (hc : swanShiftC W x ∈ M^(2*r)) :
    swanTangent W x y a b ∈ M^(3*r) := by
  let t := swanTangent W x y a b
  let s := swanShiftT W x + swanShiftC W x*(a-x)
  have hs : s ∈ M^(3*r) := by
    apply Ideal.add_mem _ ht
    rw [show 3*r = 2*r+r by omega,pow_add]
    exact Ideal.mul_mem_mul hc hu
  have he : t*(t+s) = swanShiftT W x*(a-x)^3 := by
    have e := swan_tangent_displacement W x y a b h h' hr
    change t*(t+s) = _
    rw [show t+s = t+swanShiftT W x+swanShiftC W x*(a-x) by unfold s; ring]
    exact e
  have hh : t*(t+s) ∈ M^(3*r+3*r) := by
    rw [he,pow_add]
    apply Ideal.mul_mem_mul ht
    rw [mul_comm, pow_mul]
    exact Ideal.pow_mem_pow hu 3
  by_contra hn
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  have ht₀ : t ≠ 0 := fun e => hn (show t ∈ M^(3*r) by rw [e]; exact zero_mem _)
  obtain ⟨d,hd,hd'⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) t ht₀
  rw [←hM] at hd hd'
  have hle : d < 3*r := by
    by_contra e
    exact hn (Ideal.pow_le_pow_right (by omega) hd)
  have hs' : s ∈ M^(d+1) := Ideal.pow_le_pow_right hle hs
  have hts := Ideal.add_mem _ hd (Ideal.pow_le_pow_right (Nat.le_succ d) hs')
  have hts' : t+s ∉ M^(d+1) := fun e => hd' (by
    rw [←add_sub_cancel_right t s]
    exact Ideal.sub_mem _ e hs')
  exact swan_depth_product v L _ _ _ _ hd hd' hts hts'
    (Ideal.pow_le_pow_right (by omega) hh)


theorem swan_tangent_bound (W : WeierstrassCurve B) (x y : B)
    (h : W.toAffine.Equation x y) (hr : W.Ψ₃.eval x = 0)
    (r : ℕ) (ht : swanShiftT W x ∈ M^(3*r)) (ht' : swanShiftT W x ∉ M^(3*r+1))
    (hc : swanShiftC W x ∈ M^(2*r))
    (ha : ∀ i : I, W.toAffine.Equation (τ i.val x) (τ i.val y) ∧ τ i.val x-x ∈ M^r)
    (z : I) (hz₁ : τ z.val x = x) (hz₂ : τ z.val y = W.toAffine.negY x y)
    (n : ℕ) (hz : z.val ∈ localLowerGroup v L n) (hz' : z.val ∉ localLowerGroup v L (n+1))
    (h₁ : ∀ i : I, i ≠ z → i ≠ 1 → i.val ∉ localLowerGroup v L n)
    (k : I → ℕ) (hk : ∀ i : I, i ≠ 1 → i.val ∈ localLowerGroup v L (k i) ∧
      i.val ∉ localLowerGroup v L (k i+1)) :
    (∑ i ∈ Finset.univ.erase 1, (k i+1)) + (n+1) ≤ 3*r := by
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  obtain ⟨P,hP⟩ := swan_interpolate v L π hπ hJ x
  obtain ⟨Q,hQ⟩ := swan_interpolate v L π hπ hJ y
  obtain ⟨U,hU,he⟩ := swan_tangent_polynomial W x y π P Q (hP 1) (hQ 1)
  have h₀ (i : I) : (τ i.val π-π)*U.eval (τ i.val π) =
      swanTangent W x y (τ i.val x) (τ i.val y) := by
    rw [he _ _ h,hP,hQ]
    rw [hP,hQ]
    exact (ha i).1
  apply swan_different_bound v L π hπ hJ U z n _ ((swan_uniformizer_test v L π hJ _ z.property n).mp hz)
    (mt (swan_uniformizer_test v L π hJ _ z.property (n+1)).mpr hz')
    (fun i hi hi' => mt (swan_uniformizer_test v L π hJ _ i.property n).mpr (h₁ i hi hi')) hU _ _ k hk
  · intro i
    rw [h₀]
    exact swan_tangent_depth v L W x y _ _ h (ha i).1 hr r (ha i).2 ht hc
  · rw [h₀,hz₁,hz₂,swan_tangent_neg W x y h]
    exact fun e => ht' (neg_neg (swanShiftT W x) ▸ (M^(3*r+1)).neg_mem e)

end SelmerRank.HigherRecord
