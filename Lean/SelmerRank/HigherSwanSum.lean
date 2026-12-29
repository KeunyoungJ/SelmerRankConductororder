import SelmerRank.HigherSwanTameFactor

/-! Pairing the higher groups at the dyadic jumps. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter IsLocalRing Polynomial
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

omit [FiniteDimensional (LocalField v) L] in
theorem swan_pair_sum (f : ℕ → ℕ) (n : ℕ) (h₁ : 4 ∣ f 1)
    (he : ∀ i, 0 < i → i ≤ n → 2 ∣ f i)
    (hp : ∀ i, 0 < i → i < n → i % 2 ≠ n % 2 → f i = f (i+1)) :
    4 ∣ ∑ i ∈ Finset.range n, f (i+1) := by
  suffices ∀ m, m ≤ n → m % 2 = n % 2 → 4 ∣ ∑ i ∈ Finset.range m, f (i+1) from
    this n le_rfl rfl
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => intro _ _; simpa using h₁
  | more m ih _ =>
    intro hm hpar
    rw [Finset.sum_range_succ,Finset.sum_range_succ,hp (m+1) (by omega) (by omega) (by omega)]
    rw [add_assoc]
    apply dvd_add (ih (by omega) (by omega))
    obtain ⟨k,hk⟩ := he (m+2) (by omega) hm
    rw [hk]
    omega

omit [FiniteDimensional (LocalField v) L] in
theorem swan_triple_sum (f : ℕ → ℕ) (n : ℕ) (hn : 3 ∣ n)
    (h : ∀ i, 0 < i → i ≤ n → f i % 3 = 2) :
    3 ∣ ∑ i ∈ Finset.range n, f (i+1) := by
  suffices ∀ m, m ≤ n → (∑ i ∈ Finset.range m, f (i+1)) % 3 = (2*m) % 3 by
    rw [Nat.dvd_iff_mod_eq_zero,this n le_rfl,Nat.mul_mod, Nat.mod_eq_zero_of_dvd hn]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ,Nat.add_mod,ih (by omega),h (m+1) (by omega) hm]
    omega

omit [FiniteDimensional (LocalField v) L] in
theorem swan_dyadic_sum (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (n : ℕ) (z : lowerSubgroup v (localDivisionField v W) 0) (hz : z ≠ 1)
    (ht : ∀ i, i ≤ n → z.val ∈ localLowerGroup v (localDivisionField v W) i)
    (ht' : ∀ i, n < i → ∀ σ ∈ localLowerGroup v (localDivisionField v W) i, σ = 1) :
    ∀ᶠ m : ℕ in atTop, ∑ i ∈ Finset.range m, localSwanTerm v W (i+1) =
      2 * ∑ i ∈ Finset.range n, Nat.card (localLowerGroup v (localDivisionField v W) (i+1)) := by
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Finset.sum_subset (Finset.range_mono hm : Finset.range n ⊆ Finset.range m),
    Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [swan_dyadic_term v W hv hW _ (Nat.succ_pos _),
      ite_eq_left ⟨z.val,ht _ (Finset.mem_range.mp hi),fun e => hz (Subtype.ext e)⟩]
  · intro i _ hi
    exact local_swan_zero_at v W hW _ (ht' _ (by simpa [Finset.mem_range] using hi))


theorem swan_square_step (hv : residueCharacteristic v = 2) (ρ : I)
    (h : (ρ^2).val ∈ localLowerGroup v L 1) : ρ.val ∈ localLowerGroup v L 1 := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  obtain ⟨a,ha⟩ := swan_integral_uniformizer v L π hπ hJ ρ
  have he := (swan_uniformizer_test v L π hJ _ (ρ^2).property 1).mp h
  rw [pow_two ρ,swan_integral_mul,ha,map_mul,ha, mul_assoc,show π*(a.val*τ ρ.val a.val)-π =
    π*(a.val*τ ρ.val a.val-1) by ring,pow_two,hJ,Ideal.span_singleton_mul_span_singleton,
    Ideal.mem_span_singleton] at he
  obtain ⟨c,hc⟩ := he
  have ht : a.val*τ ρ.val a.val-1 ∈ M := by
    rw [hJ,Ideal.mem_span_singleton]
    exact ⟨c,mul_left_cancel₀ hπ (by rw [hc,mul_assoc])⟩
  have he' := (local_lower_iff v L 0 _).mp ρ.property a.val
  rw [pow_one] at he'
  have hh : (a.val-1)^2 ∈ M := by
    rw [show (a.val-1)^2 = a.val*τ ρ.val a.val-1 - a.val*(τ ρ.val a.val-a.val) -
      2*(a.val-1) by ring]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ ht (Ideal.mul_mem_left _ _ he'))
      (Ideal.mul_mem_right _ _ (swan_two_maximal v L hv))
  have hh' : a.val-1 ∈ M := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,←residue_eq_zero_iff,map_pow] at hh
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,←residue_eq_zero_iff]
    rw [pow_two] at hh
    exact (mul_eq_zero.mp hh).elim id id
  apply (swan_uniformizer_test v L π hJ _ ρ.property 1).mpr
  rw [ha,show π*a.val-π = π*(a.val-1) by ring,pow_two]
  exact Ideal.mul_mem_mul (by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)) hh'

theorem swan_four_order (hv : residueCharacteristic v = 2) (h : 4 ∣ Nat.card I) :
    4 ∣ Nat.card (lowerSubgroup v L 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G:=I) 2 (n:=2) h
  have hle : H.map (lowerSubgroup v L 0).subtype ≤ lowerSubgroup v L 1 := by
    rintro _ ⟨σ,hs,rfl⟩
    have he : (σ^4 : I) = 1 := by
      have he' : (⟨σ,hs⟩ : H)^4 = 1 := by rw [show 4 = Nat.card H from hH.symm]; exact pow_card_eq_one'
      exact congrArg Subtype.val he'
    apply swan_square_step v L hv σ
    apply swan_square_step v L hv (σ^2)
    rw [←pow_mul,he]
    exact (lowerSubgroup v L 1).one_mem
  have hd := Subgroup.card_dvd_of_le hle
  rw [Subgroup.card_map_of_injective (lowerSubgroup v L 0).subtype_injective,hH] at hd
  exact hd

end SelmerRank.HigherRecord
