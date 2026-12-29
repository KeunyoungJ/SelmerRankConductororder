import SelmerRank.HigherSwanLagrange
import SelmerRank.HigherSwanTruncation

/-! The conjugates of a uniformizer separate inertia elements.
Their pairwise differences give exact lower jumps. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField IsLocalRing
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
local notation "J" => IsLocalRing.maximalIdeal A

theorem lower_exact_depth (π : A) (hπ : π ≠ 0) (hJ : J = Ideal.span {π})
    (x : A) (hx : x ≠ 0) : ∃ n : ℕ, x ∈ (J)^n ∧ x ∉ (J)^(n+1) := by
  obtain ⟨n,hn⟩ := exists_maximalIdeal_pow_eq_of_principal A (by rw [hJ]; infer_instance)
    (Ideal.span {x}) (mt Ideal.span_singleton_eq_bot.mp hx)
  refine ⟨n,hn ▸ Ideal.subset_span (Set.mem_singleton _),?_⟩
  rw [hJ,Ideal.span_singleton_pow] at hn
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hn.symm
  rw [←hu]
  apply lower_power_nonzero _ π hπ hJ
  exact fun h => (mem_maximalIdeal _ |>.mp h) u.isUnit

theorem lower_depth_eq (π : A) (hπ : π ≠ 0) (hJ : J = Ideal.span {π})
    (x : A) (hx : x ∈ J) (hx' : x ≠ 0) :
    ∃ n : ℕ, x ∈ (J)^(n+1) ∧ x ∉ (J)^(n+2) := by
  obtain ⟨n,h,h'⟩ := lower_exact_depth π hπ hJ x hx'
  cases n with
  | zero => exact (h' (by simpa using hx)).elim
  | succ n => exact ⟨n,h,h'⟩

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L

omit [FiniteDimensional (LocalField v) L] in
theorem swan_integral_mul (σ ρ : I) (x : B) : τ (σ*ρ).val x = τ σ.val (τ ρ.val x) := rfl

omit [FiniteDimensional (LocalField v) L] in
theorem swan_integral_injective (σ : I) : Function.Injective (τ σ.val) :=
  fun _ _ h => Subtype.ext (σ.val.injective (congrArg Subtype.val h))

theorem swan_uniformizer_injective (π : B) (hπ : M = Ideal.span {π}) :
    Function.Injective (fun σ : I => τ σ.val π) := by
  intro σ ρ he
  change τ σ.val π = τ ρ.val π at he
  have h : τ (ρ⁻¹*σ).val π = π := by
    rw [swan_integral_mul,he,←swan_integral_mul,inv_mul_cancel]
    rfl
  have hs : (ρ⁻¹*σ).val = 1 := by
    apply local_lower_separation v L
    intro m
    apply (swan_uniformizer_test v L π hπ _ (ρ⁻¹*σ).property m).mpr
    rw [h,sub_self]
    exact zero_mem _
  exact inv_mul_eq_one.mp (Subtype.ext hs) |>.symm

theorem swan_jump (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π}) (σ : I) (hσ : σ ≠ 1) :
    ∃ n : ℕ, σ.val ∈ localLowerGroup v L n ∧ σ.val ∉ localLowerGroup v L (n+1) := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  have he : τ σ.val π - π ≠ 0 :=
    fun h => hσ (swan_uniformizer_injective v L π hJ (sub_eq_zero.mp h))
  have hm : τ σ.val π - π ∈ M := by
    simpa using (local_lower_iff v L 0 _).mp σ.property π
  have h₁ : M = IsLocalRing.maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  rw [h₁] at hm
  obtain ⟨n,h,h'⟩ := lower_depth_eq π hπ (h₁.symm.trans hJ) _ hm he
  refine ⟨n,?_,?_⟩
  · rw [swan_uniformizer_test v L π hJ _ σ.property,h₁]
    exact h
  · rw [swan_uniformizer_test v L π hJ _ σ.property,h₁]
    exact h'


theorem swan_jump_congruence (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π}) (σ ρ : I)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hσ : σ.val ∈ localLowerGroup v L a) (hσ' : σ.val ∉ localLowerGroup v L (a+1))
    (hρ : ρ.val ∈ localLowerGroup v L b) (hρ' : ρ.val ∉ localLowerGroup v L (b+1))
    (hc : σ * ρ = ρ * σ) : (b:B)-a ∈ M := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  have hM : M = IsLocalRing.maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  have hp : (M).IsPrime := hM.symm ▸ (IsLocalRing.maximalIdeal.isMaximal B).isPrime
  exact lower_commuting M (τ σ.val) (τ ρ.val) π hπ hJ hp a b ha hb
    ((local_lower_iff v L a _).mp hσ) ((local_lower_iff v L b _).mp hρ)
    (mt (swan_uniformizer_test v L π hJ _ σ.property (a+1)).mpr hσ')
    (mt (swan_uniformizer_test v L π hJ _ ρ.property (b+1)).mpr hρ')
    (congrArg (fun i : I => τ i.val π) hc)

theorem swan_jump_last (π : B) (hJ : M = Ideal.span {π}) (σ : I)
    (m : ℕ) (hm : 0 < m) (hσ : σ.val ∈ localLowerGroup v L m)
    (ht : (2:B) ∈ M) :
    (σ^2).val ∈ localLowerGroup v L (m+1) := by
  have hs := (local_lower_iff v L m _).mp hσ
  have e := lower_group_gain M (τ σ.val) hs (m+1) _ (hs π)
  rw [map_sub] at e
  apply (swan_uniformizer_test v L π hJ _ (σ^2).property _).mpr
  rw [pow_two,swan_integral_mul,show τ σ.val (τ σ.val π) - π =
    (τ σ.val (τ σ.val π) - τ σ.val π - (τ σ.val π - π)) + 2 * (τ σ.val π - π) by ring]
  apply Ideal.add_mem
  · exact Ideal.pow_le_pow_right (by omega : m+2 ≤ m+(m+1)) e
  · rw [show m+1+1 = 1+(m+1) by omega,pow_add,pow_one]
    exact Ideal.mul_mem_mul ht (hs π)


omit [FiniteDimensional (LocalField v) L] in
theorem swan_integral_mem (σ : I) (x : B) : τ σ.val x ∈ M ↔ x ∈ M := by
  have h : τ σ.val x - x ∈ M := by simpa using (local_lower_iff v L 0 _).mp σ.property x
  exact ⟨fun hx => sub_sub_cancel (τ σ.val x) x ▸ Ideal.sub_mem _ hx h,
    fun hx => sub_add_cancel (τ σ.val x) x ▸ Ideal.add_mem _ h hx⟩

omit [FiniteDimensional (LocalField v) L] in
theorem swan_integral_uniformizer (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (σ : I) : ∃ u : Bˣ, τ σ.val π = π * u.val := by
  have hp : π ∈ M := by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)
  have e := (swan_integral_mem v L σ π).mpr hp
  rw [hJ,Ideal.mem_span_singleton] at e
  obtain ⟨a,ha⟩ := e
  have e' := (swan_integral_mem v L σ⁻¹ π).mpr hp
  rw [hJ,Ideal.mem_span_singleton] at e'
  obtain ⟨b,hb⟩ := e'
  have h : π = π * (a * τ σ.val b) := by
    rw [←mul_assoc,←ha,←map_mul,←hb,←swan_integral_mul,mul_inv_cancel]
    rfl
  have he : 1 = a * τ σ.val b := mul_left_cancel₀ hπ ((mul_one π).trans h)
  exact ⟨⟨a,τ σ.val b,he.symm,by rw [mul_comm,←he]⟩,ha⟩

end SelmerRank.HigherRecord
