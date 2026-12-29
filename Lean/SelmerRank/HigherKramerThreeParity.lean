import SelmerRank.HigherSwanConstant
import SelmerRank.HigherSwanThreeDelta

/-! A square root of the discriminant has half the transferred depth.
An inertia element negating it forces odd base depth at odd residue characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L] [Normal (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v
local notation "O" => LocalIntegers v

theorem swan_three_depth_parity (hv : residueCharacteristic v = 3)
    (W : WeierstrassCurve F) (hW : W.IsIntegral O) (hd : W.Δ ≠ 0)
    (z : B) (hz : z.val^2 = (W⁄L).Δ) :
    (Nat.card I = 3 → 2 ∣ completionOrder v W.Δ) ∧
    (∀ ρ : I, τ ρ.val z = -z → ¬ 2 ∣ completionOrder v W.Δ) := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure O L
  let : IsDiscreteValuationRing B := swan_dvr v L
  let : IsDiscreteValuationRing C := swan_dvr v L
  let := hW
  let V := W.integralModel O
  have he : algebraMap O F V.Δ = W.Δ := integralModel_Δ_eq O W
  have hn : V.Δ ≠ 0 := fun h => hd (by rw [←he,h,map_zero])
  have h₀ : 0 ≤ completionOrder v W.Δ := by
    rw [←he]
    exact (swan_base_depth v V.Δ hn 0).mp (by simp)
  let n := (completionOrder v W.Δ).toNat
  have h := swan_order_transfer v L V.Δ hn n (by rw [he,Int.toNat_of_nonneg h₀])
  have hx : z^2 = (algebraMap O C V.Δ : B) := by
    apply Subtype.ext
    change z.val^2 = (algebraMap O C V.Δ).val
    rw [hz,baseChange,map_Δ]
    change algebraMap F L W.Δ = algebraMap F L (algebraMap O F V.Δ)
    rw [he]
  have hzn : z ≠ 0 := by
    intro e
    rw [e,show (0:B).val = 0 from rfl,zero_pow (by decide),baseChange,map_Δ] at hz
    exact hd ((map_eq_zero _).mp hz.symm)
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  obtain ⟨k,hk,hk'⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) z hzn
  rw [←hM] at hk hk'
  have h₂ : z^2 ∈ M^(k+k) := by rw [pow_two,pow_add]; exact Ideal.mul_mem_mul hk hk
  have h₂' : z^2 ∉ M^(k+k+1) := by rw [pow_two]; exact swan_depth_product v L _ _ _ _ hk hk' hk hk'
  have h₃ : k+k = Nat.card I*n := by
    have h₂a := hx ▸ h₂
    have h₂b := hx ▸ h₂'
    rw [hM] at h₂a h₂b
    apply le_antisymm
    · by_contra e
      exact h.2 (Ideal.pow_le_pow_right (by omega) h₂a)
    · by_contra e
      exact h₂b (Ideal.pow_le_pow_right (by omega) h.1)
  have hn' : (n:ℤ) = completionOrder v W.Δ := Int.toNat_of_nonneg h₀
  constructor
  · intro hc
    rw [hc] at h₃
    omega
  intro ρ hρ ht
  obtain ⟨m,hm⟩ := ht
  have hmn : 0 ≤ m := by omega
  have h₄ : k = Nat.card I*m.toNat := by
    have e : n = 2*m.toNat := by omega
    rw [e,mul_left_comm] at h₃
    omega
  obtain ⟨t,ht,ht'⟩ := swan_base_uniformizer v
  have h₅ := swan_order_transfer v L t ht.ne_zero 1 (by rw [completionOrder,ht']; simp)
  dsimp only at h₅
  rw [mul_one] at h₅
  let a : B := algebraMap O C t
  have ha : z ∈ Ideal.span {a^m.toNat} := by
    have h₆ : maximalIdeal C ^ Nat.card I = Ideal.span {algebraMap O C t} := by
      rw [←swan_base_power v L,ht.maximalIdeal_eq,Ideal.map_span,Set.image_singleton]
    rw [←Ideal.span_singleton_pow,←show maximalIdeal B ^ Nat.card I = Ideal.span {a} from h₆]
    rw [←pow_mul,←h₄]
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hk
    exact hk
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ha
  have ha' : τ ρ.val a = a := by
    apply Subtype.ext
    change ρ.val (algebraMap F L (algebraMap O F t)) = _
    exact ρ.val.commutes _
  have hq := congrArg (τ ρ.val) hu
  rw [hρ,map_mul,map_pow,ha',hu,←mul_neg] at hq
  have hn₁ : a^m.toNat ≠ 0 := fun e => hzn (by rw [hu,e,zero_mul])
  have hn₂ := mul_left_cancel₀ hn₁ hq
  have hx' : 2*u ∈ M := by
    rw [show 2*u = -(τ ρ.val u-u) by linear_combination -hn₂]
    exact (M).neg_mem (by simpa using (local_lower_iff v L 0 _).mp ρ.property u)
  have hU : IsUnit (2:B) := by
    have h' := (local_prime_unit v 2 (by rw [hv]; decide)).map (algebraMap O C)
    rw [map_natCast] at h'
    exact h'
  have hU' : u ∈ M := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hx' ⊢
    exact ((maximalIdeal.isMaximal B).isPrime.mem_or_mem hx').resolve_left
      (fun e => (mem_maximalIdeal _ |>.mp e) hU)
  apply hk'
  rw [hu,pow_succ]
  apply Ideal.mul_mem_mul _ hU'
  rw [h₄,pow_mul]
  apply Ideal.pow_mem_pow
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  exact h₅.1

end SelmerRank.HigherRecord

