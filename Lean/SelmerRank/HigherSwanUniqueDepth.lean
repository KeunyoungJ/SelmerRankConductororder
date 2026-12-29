import SelmerRank.HigherSwanTangent

/-! If an integral polynomial has a unique value of least depth, that depth dominates the depth of the nodal denominator. -/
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
theorem swan_denom_ratio (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π}) (i z : I) :
    ∃ u : Bˣ, swanDenominator v L π i = u.val * swanDenominator v L π z := by
  obtain ⟨a,ha⟩ := swan_denom_associated v L π hπ hJ i
  obtain ⟨b,hb⟩ := swan_denom_associated v L π hπ hJ z
  refine ⟨a*b⁻¹,?_⟩
  rw [ha,hb,Units.val_mul,mul_assoc,←mul_assoc (b⁻¹).val,Units.inv_mul,one_mul]

theorem swan_unique_depth (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (P : Polynomial B) (z : I) (d : ℕ) (hz : P.eval (τ z.val π) ∈ M^d)
    (hz' : P.eval (τ z.val π) ∉ M^(d+1))
    (h : ∀ i : I, i ≠ z → P.eval (τ i.val π) ∈ M^(d+1)) :
    swanDenominator v L π z ∣ P.eval (τ z.val π) := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  let : Fintype I := swanInertiaFinite v L
  let : DecidableEq I := Classical.typeDecidableEq I
  have he (i : I) : swanDenominator v L π i =
      (Lagrange.nodal (Finset.univ.erase i) (fun j : I => τ j.val π)).eval (τ i.val π) := by
    unfold swanDenominator
    congr 5
    all_goals exact Subsingleton.elim _ _
  rw [he]
  refine lower_unique_dvd (B).subtype (fun i : I => τ i.val π) Subtype.val_injective (swan_uniformizer_injective v L π hJ)
    P z ?_ ?_
  · intro i
    obtain ⟨u,hu⟩ := swan_denom_ratio v L π hπ hJ i z
    rw [he,he] at hu
    exact ⟨u,hu⟩
  intro i hi
  obtain ⟨a,ha,ha'⟩ := lower_power_exact M π hJ d _ hz hz'
  have hu : IsUnit a := not_not.mp (by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at ha'
    exact fun h' => ha' ((mem_maximalIdeal _).mpr h'))
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨b,hb⟩ := (show π^(d+1) ∣ P.eval (τ i.val π) by
    have he := h i hi
    rw [hJ,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at he
    exact he)
  refine ⟨π*b*(u⁻¹).val,?_,?_⟩
  · rw [←IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)))
  · rw [ha,hb,pow_succ,show π*b*(u⁻¹).val*(π^d*u.val) = π^d*π*b*((u⁻¹).val*u.val) by ring,
      Units.inv_mul,mul_one]


theorem swan_deepest_denom (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (P : Polynomial B) (z : I) (n k : ℕ)
    (hz : τ z.val π - π ∈ M^(n+1)) (hz' : τ z.val π - π ∉ M^(n+2))
    (h : ∀ i : I, i ≠ z → i ≠ 1 → τ i.val π - π ∉ M^(n+1))
    (hp : P.eval π = 0)
    (he : ∀ i : I, (τ i.val π-π)*P.eval (τ i.val π) ∈ M^k)
    (he' : (τ z.val π-π)*P.eval (τ z.val π) ∉ M^(k+1)) :
    swanDenominator v L π z ∣ P.eval (τ z.val π) ∧ n+1 ≤ k := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  have hd : P.eval (τ z.val π) ≠ 0 := fun e => he' (by rw [e,mul_zero]; exact zero_mem _)
  obtain ⟨d,ha,ha'⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) _ hd
  rw [←hM] at ha ha'
  have h₁ : k = n+1+d := by
    have h₂ := swan_depth_product v L _ _ _ _ hz hz' ha ha'
    have h₃ : (τ z.val π-π)*P.eval (τ z.val π) ∈ M^(n+1+d) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul hz ha
    apply le_antisymm
    · by_contra hh
      exact h₂ (Ideal.pow_le_pow_right (by omega) (he z))
    · by_contra hh
      exact he' (Ideal.pow_le_pow_right (by omega) h₃)
  refine ⟨swan_unique_depth v L π hπ hJ P z d ha ha' ?_,by omega⟩
  intro i hi
  by_cases h₀ : i = 1
  · subst i
    exact hp.symm ▸ zero_mem _
  by_contra h'
  have h₂ : τ i.val π-π ≠ 0 := fun e => h₀ (swan_uniformizer_injective v L π hJ (sub_eq_zero.mp e))
  have h₃ : P.eval (τ i.val π) ≠ 0 := fun e => h' (by rw [e]; exact zero_mem _)
  obtain ⟨a,ha₁,ha₂⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) _ h₂
  obtain ⟨b,hb₁,hb₂⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) _ h₃
  rw [←hM] at ha₁ ha₂ hb₁ hb₂
  have h₄ : a ≤ n := by
    by_contra e
    exact h i hi h₀ (Ideal.pow_le_pow_right (by omega) ha₁)
  have h₅ : b ≤ d := by
    by_contra e
    exact h' (Ideal.pow_le_pow_right (by omega) hb₁)
  exact swan_depth_product v L _ _ _ _ ha₁ ha₂ hb₁ hb₂
    (Ideal.pow_le_pow_right (by omega) (he i))


theorem swan_different_bound (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (P : Polynomial B) (z : I) (n k : ℕ)
    (hz : τ z.val π - π ∈ M^(n+1)) (hz' : τ z.val π - π ∉ M^(n+2))
    (h : ∀ i : I, i ≠ z → i ≠ 1 → τ i.val π - π ∉ M^(n+1))
    (hp : P.eval π = 0)
    (he : ∀ i : I, (τ i.val π-π)*P.eval (τ i.val π) ∈ M^k)
    (he' : (τ z.val π-π)*P.eval (τ z.val π) ∉ M^(k+1))
    (r : I → ℕ) (hr : ∀ i : I, i ≠ 1 → i.val ∈ localLowerGroup v L (r i) ∧
      i.val ∉ localLowerGroup v L (r i+1)) :
    (∑ i ∈ Finset.univ.erase 1, (r i+1)) + (n+1) ≤ k := by
  let : Fintype I := swanInertiaFinite v L
  obtain ⟨b,hb⟩ := (swan_deepest_denom v L π hπ hJ P z n k hz hz' h hp he he').1
  have hd : swanDenominator v L π 1 ∈ M^(∑ i ∈ Finset.univ.erase 1, (r i+1)) := by
    rw [←swan_denom_depth v L π hJ r hr]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hd' : swanDenominator v L π z ∈ M^(∑ i ∈ Finset.univ.erase 1, (r i+1)) := by
    rw [swan_denom_orbit]
    exact (swan_depth_action v L z _ _).mpr hd
  have h₁ := Ideal.mul_mem_mul hz (Ideal.mul_mem_right b _ hd')
  rw [←hb,←pow_add] at h₁
  by_contra hn
  rw [add_comm (n+1)] at h₁
  have h₂ : k+1 ≤ (∑ i ∈ Finset.univ.erase 1, (r i+1)) + (n+1) := by
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro h'
    apply hn
    convert h' using 3
    ext i
    simp
  exact he' (Ideal.pow_le_pow_right h₂ h₁)

end SelmerRank.HigherRecord
