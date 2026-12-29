import SelmerRank.HigherSwanLast

/-! The tame scalar on a uniformizer and its action on a commuting higher jump. -/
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

theorem swan_tame_scalar (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (σ ρ : I) (h : σ * ρ = ρ * σ) (n : ℕ)
    (hσ : σ.val ∈ localLowerGroup v L n)
    (hσ' : σ.val ∉ localLowerGroup v L (n+1))
    (a : Bˣ) (ha : τ ρ.val π = π*a.val) : a.val^n - 1 ∈ M := by
  have h₁ := (swan_uniformizer_test v L π hJ _ σ.property n).mp hσ
  have h₂ := mt (swan_uniformizer_test v L π hJ _ σ.property (n+1)).mpr hσ'
  obtain ⟨u,hu,hu₁,hu₂⟩ := lower_jump_parameter M (τ σ.val) π hπ hJ n h₁ h₂
  obtain ⟨b,hb,hb'⟩ := lower_power_exact M π hJ n u hu₁ hu₂
  have e := congrArg (fun s : I => τ s.val π) h
  change τ σ.val (τ ρ.val π) = τ ρ.val (τ σ.val π) at e
  rw [ha,hu,map_mul,map_mul,ha,hu,show τ ρ.val (1+u) = 1 + τ ρ.val u from (map_add (τ ρ.val) 1 u).trans (congrArg (· + τ ρ.val u) (map_one _))] at e
  have ht := mul_left_cancel₀ hπ (show π*((1+u)*τ σ.val a.val) =
      π*(a.val*(1+τ ρ.val u)) by simpa only [mul_assoc] using e)
  have h₃ : a.val*(τ ρ.val u-u) ∈ (M)^(n+1) := by
    rw [show a.val*(τ ρ.val u-u) = (1+u)*(τ σ.val a.val-a.val) by linear_combination -ht]
    exact Ideal.mul_mem_left _ _ ((local_lower_iff v L n _).mp hσ a.val)
  rw [hb,map_mul,map_pow,ha,mul_pow,show a.val*(π^n*a.val^n*τ ρ.val b-π^n*b) =
    π^n*(a.val*(a.val^n*τ ρ.val b-b)) by ring] at h₃
  have hx : a.val*(a.val^n*τ ρ.val b-b) ∈ M := by
    by_contra hn
    exact lower_power_nonzero M π hπ hJ n _ hn h₃
  let : IsDiscreteValuationRing B := swan_dvr v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  have hp : (M).IsPrime := hM.symm ▸ (maximalIdeal.isMaximal B).isPrime
  have he : a.val^n*τ ρ.val b-b ∈ M := (hp.mem_or_mem hx).resolve_left
    (fun e => (mem_maximalIdeal _ |>.mp (hM ▸ e)) a.isUnit)
  have hz : τ ρ.val b-b ∈ M := by simpa using (local_lower_iff v L 0 _).mp ρ.property b
  have hy : (a.val^n-1)*b ∈ M := by
    rw [show (a.val^n-1)*b = (a.val^n*τ ρ.val b-b)-a.val^n*(τ ρ.val b-b) by ring]
    exact Ideal.sub_mem _ he (Ideal.mul_mem_left _ _ hz)
  exact (hp.mem_or_mem hy).resolve_right hb'


omit [FiniteDimensional (LocalField v) L] in
theorem swan_tame_cube (π : B) (hπ : π ≠ 0) (ρ : I) (hρ : ρ^3 = 1)
    (a : Bˣ) (ha : τ ρ.val π = π*a.val) : a.val^3 - 1 ∈ M := by
  have e : τ ρ.val (τ ρ.val (τ ρ.val π)) = π := by
    rw [←swan_integral_mul,←swan_integral_mul,show ρ*ρ*ρ = ρ^3 by rw [pow_succ,pow_two],hρ]
    rfl
  rw [ha,map_mul,ha,map_mul,map_mul,ha] at e
  have e' := mul_left_cancel₀ hπ
    (show π*(a.val*τ ρ.val a.val*τ ρ.val (τ ρ.val a.val)) = π*1 by rw [mul_one]; simpa only [mul_assoc] using e)
  have h₁ : τ ρ.val a.val - a.val ∈ M := by simpa using (local_lower_iff v L 0 _).mp ρ.property a.val
  have h₂ : τ ρ.val (τ ρ.val a.val) - τ ρ.val a.val ∈ M := by
    simpa using (local_lower_iff v L 0 _).mp ρ.property (τ ρ.val a.val)
  rw [show a.val^3-1 = a.val^3 - a.val*τ ρ.val a.val*τ ρ.val (τ ρ.val a.val) by rw [e']]
  rw [show a.val^3 - a.val*τ ρ.val a.val*τ ρ.val (τ ρ.val a.val) =
    -a.val^2*(τ ρ.val a.val-a.val) - a.val*τ ρ.val a.val*
      ((τ ρ.val (τ ρ.val a.val) - τ ρ.val a.val)+(τ ρ.val a.val-a.val)) by ring]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ (Ideal.add_mem _ h₂ h₁))

theorem swan_tame_order (hv : residueCharacteristic v = 2) (π : B)
    (hJ : M = Ideal.span {π}) (ρ : I) (hρ : ρ^3 = 1) (hn : ρ ≠ 1)
    (a : Bˣ) (ha : τ ρ.val π = π*a.val) :
    a.val - 1 ∉ M := by
  intro hx
  have h : ρ.val ∈ localLowerGroup v L 1 := by
    apply (swan_uniformizer_test v L π hJ _ ρ.property 1).mpr
    rw [ha,show π*a.val-π = π*(a.val-1) by ring,pow_two]
    exact Ideal.mul_mem_mul (by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)) hx
  apply hn
  apply Subtype.ext
  apply local_lower_group_prime_to_order v L ρ.val 1 (by decide) h 3 (local_prime_unit v 3 (by rw [hv]; decide))
  intro x
  have h' : ρ.val^3 = 1 := congrArg Subtype.val hρ
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact congrArg (fun s => s x) h'


theorem swan_tame_divides (hv : residueCharacteristic v = 2) (σ ρ : I) (hc : σ * ρ = ρ * σ)
    (n : ℕ) (hσ : σ.val ∈ localLowerGroup v L n)
    (hσ' : σ.val ∉ localLowerGroup v L (n+1)) (hρ : ρ^3 = 1) (hn : ρ ≠ 1) :
    3 ∣ n := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  obtain ⟨a,ha⟩ := swan_integral_uniformizer v L π hπ hJ ρ
  have h := swan_tame_scalar v L π hπ hJ σ ρ hc n hσ hσ' a ha
  have h₃ := swan_tame_cube v L π hπ ρ hρ a ha
  have h₁ := swan_tame_order v L hv π hJ ρ hρ hn a ha
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,←residue_eq_zero_iff,map_sub,map_one,
    sub_eq_zero] at h h₃ h₁
  rw [map_pow] at h h₃
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [←orderOf_eq_prime_iff.mpr ⟨h₃,h₁⟩]
  exact orderOf_dvd_of_pow_eq_one h


omit [FiniteDimensional (LocalField v) L] in
theorem swan_conjugate (σ ρ : I) (i : ℕ) (hσ : σ.val ∈ localLowerGroup v L i) :
    (ρ * σ * ρ⁻¹).val ∈ localLowerGroup v L i := by
  rw [local_lower_iff] at hσ ⊢
  intro x
  let y := τ (ρ⁻¹).val x
  have h := hσ y
  have e := lower_group_gain M (τ ρ.val) ((local_lower_iff v L 0 _).mp ρ.property) (i+1) _ h
  rw [zero_add] at e
  have ht := (M^(i+1)).add_mem e h
  rw [sub_add_cancel,map_sub,show τ ρ.val y = x from by
    unfold y
    rw [←swan_integral_mul,mul_inv_cancel]
    rfl] at ht
  exact ht

omit [FiniteDimensional (LocalField v) L] in
theorem swan_central (W : WeierstrassCurve (LocalField v)) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (z ρ : lowerSubgroup v (localDivisionField v W) 0)
    (hz : z^2 = 1) (hz' : z ≠ 1) : z * ρ = ρ * z := by
  have e : (ρ*z*ρ⁻¹)^2 = 1 := by rw [show (ρ*z*ρ⁻¹)^2 = ρ*z^2*ρ⁻¹ by simp [pow_two,mul_assoc],hz,mul_one,mul_inv_cancel]
  have h : ρ*z*ρ⁻¹ ≠ 1 := by
    intro he
    apply hz'
    calc
      z = ρ⁻¹*(ρ*z*ρ⁻¹)*ρ := by group
      _ = 1 := by rw [he,mul_one,inv_mul_cancel]
  have ht := swan_involution_single v W hv hW _ _ hz hz' e h
  exact (mul_inv_eq_iff_eq_mul.mp ht.symm).symm


theorem swan_jump_parity (hv : residueCharacteristic v = 2) (σ ρ : I)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hσ : σ.val ∈ localLowerGroup v L a) (hσ' : σ.val ∉ localLowerGroup v L (a+1))
    (hρ : ρ.val ∈ localLowerGroup v L b) (hρ' : ρ.val ∉ localLowerGroup v L (b+1))
    (hc : σ * ρ = ρ * σ) : a % 2 = b % 2 := by
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  let : IsDiscreteValuationRing B := swan_dvr v L
  have h := swan_jump_congruence v L π hπ hJ σ ρ a b ha hb hσ hσ' hρ hρ' hc
  have h₂ := swan_two_maximal v L hv
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,←residue_eq_zero_iff,map_sub,map_natCast,
    map_natCast,sub_eq_zero] at h
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,←residue_eq_zero_iff,map_ofNat] at h₂
  have he (n : ℕ) : (n : ResidueField B) = (↑(n%2) : ResidueField B) := by
    conv_lhs => rw [←Nat.mod_add_div n 2]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h₂,zero_mul,add_zero]
  rw [he b,he a] at h
  have hi := Nat.mod_lt a (by decide : 0 < 2)
  have hj := Nat.mod_lt b (by decide : 0 < 2)
  revert h
  generalize a%2 = x at *
  generalize b%2 = y at *
  interval_cases x <;> interval_cases y <;> norm_num


omit [FiniteDimensional (LocalField v) L] in
theorem swan_dyadic_equal_step (W : WeierstrassCurve (LocalField v))
    (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (n : ℕ) (hn : 0 < n) (z : lowerSubgroup v (localDivisionField v W) 0)
    (hz : z^2 = 1) (hz' : z ≠ 1) (ht : z.val ∈ localLowerGroup v (localDivisionField v W) n)
    (ht' : z.val ∉ localLowerGroup v (localDivisionField v W) (n+1))
    (i : ℕ) (hi : 0 < i) (he : i%2 ≠ n%2) :
    localLowerGroup v (localDivisionField v W) i = localLowerGroup v (localDivisionField v W) (i+1) := by
  let D := localDivisionField v W
  let : FiniteDimensional (LocalField v) D := local_division_field_finite v W hW
  ext σ
  constructor
  · intro h
    by_contra h'
    let ρ : lowerSubgroup v D 0 := ⟨σ,local_lower_subgroup_le v D 0 i (Nat.zero_le _) h⟩
    exact he (swan_jump_parity v D hv ρ z i n hi hn h h' ht ht'
      (swan_central v W hv hW z ρ hz hz').symm)
  · exact fun h => local_lower_subgroup_le v D i (i+1) (Nat.le_succ i) h

end SelmerRank.HigherRecord
