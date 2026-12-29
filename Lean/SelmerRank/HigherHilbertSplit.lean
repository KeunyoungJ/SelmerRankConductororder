import SelmerRank.HigherHilbertPrime
import SelmerRank.CubicFixedDivisor

/-! A local square forces a split prime in the quadratic field. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "r" => quadraticRoot d h
local notation "i" => algebraMap K L

theorem local_square_approx (v : FinitePrime K)
    (hs : ∃ y : LocalField v, y^2 = algebraMap K (LocalField v) d.val) :
    ∃ a : K, v.valuation K (a^2-d.val) < v.valuation K (4*d.val) := by
  let j := algebraMap K (LocalField v)
  obtain ⟨y,hy⟩ := hs
  have h₀ : 4*d.val ≠ 0 := mul_ne_zero (by norm_num) d.ne_zero
  let n := (coeffOrder v (4*d.val)).toNat + 1
  have hopen : IsOpen {x : LocalField v | localValuation v (x^2-j d.val) ≤ residueThreshold n} :=
    (localValuation_ball_open v n (j d.val)).preimage
    ((continuous_id (X:=LocalField v)).pow 2)
  have hm : y ∈ (fun z : LocalField v => z^2) ⁻¹' {z | localValuation v (z-j d.val) ≤ residueThreshold n} := by
    change localValuation v (y^2-j d.val) ≤ _
    rw [hy,sub_self,map_zero]
    exact zero_le
  obtain ⟨a,ha⟩ := (v.denseRange_algebraMap K).exists_mem_open hopen ⟨y,hm⟩
  change localValuation v (j a^2-j d.val) ≤ residueThreshold n at ha
  rw [←map_pow,←map_sub,localValuation_algebraMap] at ha
  have hh : residueThreshold n < v.valuation K (4*d.val) := by
    rw [valuation_eq_exp_coeffOrder _ h₀,residueThreshold,WithZero.exp_lt_exp]
    unfold n
    omega
  exact ⟨a,lt_of_le_of_lt ha hh⟩

include hσ in
theorem quadratic_split_prime (w : FinitePrime L)
    (hs : ∃ y : LocalField (underPrime K w), y^2 = algebraMap K _ d.val) :
    τ w ≠ w := by
  let v := underPrime K w
  let V := w.valuation L
  obtain ⟨a,h₁⟩ := local_square_approx d v hs
  have h₂ := pow_lt_pow_left₀ h₁ zero_le (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'
  rw [valuation_liesOver L v w,valuation_liesOver L v w] at h₂
  change V (i (a^2-d.val)) < V (i (4*d.val)) at h₂
  rw [map_sub,map_pow,←quadraticRoot_sq d h,sq_sub_sq,map_mul (i) (4:K),map_ofNat,←quadraticRoot_sq d h,
    show (4:L) * r^2 = (2*r)^2 by ring,map_mul,map_pow] at h₂
  intro hw
  have he : V (i a-r) = V (i a+r) := by
    unfold V
    have he' := transportedFinitePrime_valuation σ.toRingEquiv w (i a-r)
    change (τ w).valuation L (i a-r) = w.valuation L (σ (i a-r)) at he'
    rw [hw,map_sub σ,σ.commutes,quadraticRoot_aut_neg d h σ hσ,sub_neg_eq_add] at he'
    exact he'
  have ht : V (2*r) ≤ V (i a+r) := by
    rw [show 2*r=(i a+r)-(i a-r) by ring]
    exact (V.map_sub _ _).trans (max_le le_rfl he.le)
  rw [he,←pow_two] at h₂
  exact h₂.not_ge (pow_le_pow_left₀ zero_le ht _)

include hσ in
theorem quadratic_split_iff (v : FinitePrime K) :
    (primesAbove (K:=L) v).card = 2 ↔ ∃ y : LocalField v, y^2 = algebraMap K _ d.val := by
  obtain ⟨w,rfl⟩ : ∃ w : FinitePrime L, underPrime K w = v := CubicDivisor.over_exists v
  rw [quadratic_prime_card d h σ hσ]
  exact ⟨quadratic_prime_split d h σ hσ w,quadratic_split_prime d h σ hσ w⟩

end SelmerRank.HigherRecord

