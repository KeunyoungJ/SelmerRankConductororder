import SelmerRank.HigherMattuckValuation

/-! Scaled multiplication in the small formal subgroup. The defect
bounds are uniform in the point, including points at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "L" => LocalField v
local notation "w" => ValuationSubring.valuation (LocalIntegers v)
variable (W : WeierstrassCurve (LocalIntegers v)) (m : ℕ)
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map (ValuationSubring.subtype (LocalIntegers v))))
local notation "c" => w (m:L)
local notation "U" => formalSubgroup A W (c^2)
local notation "t" => reductionParam A W
variable (hm : 0 < (LocalIntegers v).valuation (m:LocalField v))
    (h₁ : (LocalIntegers v).valuation (m:LocalField v) < 1)

def formalScaled (Q : P) (n : ℕ) : L :=
  t (m^n • Q) / (m:L)^n

include h₁ in
theorem formal_scaled_bound (Q : P) (hq : Q ∈ U) (n : ℕ) :
    w (t (m^n • Q)) ≤ c^n * w (t Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T := m^n • Q
    have hT : T ∈ U := (U).nsmul_mem hq _
    have h := (formal_chart_nsmul A W T hT.1 m).2.1
    have h₀ : w (t T) ≤ c := hT.2.trans (by rw [pow_two]; exact mul_le_of_le_one_right zero_le h₁.le)
    have h₂ : w (t (m • T)) ≤ c * w (t T) := by
      rw [show t (m • T) = (t (m • T) - m • t T) + m • t T by ring]
      apply (w).map_add_le (h.trans ?_)
      · rw [nsmul_eq_mul,map_mul]
      · rw [pow_two]
        exact mul_le_mul' h₀ le_rfl
    rw [pow_succ',mul_smul,pow_succ',mul_assoc]
    exact h₂.trans (mul_le_mul' le_rfl ih)

include hm h₁ in
theorem formal_scaled_step (Q : P) (hq : Q ∈ U) (n : ℕ) :
    w (formalScaled v W m Q (n+1) - formalScaled v W m Q n) ≤ c^(n+1) * w (t Q) := by
  let T := m^n • Q
  have hT : T ∈ U := (U).nsmul_mem hq _
  have hm₀ := (w).pos_iff.mp hm
  have h := (formal_chart_nsmul A W T hT.1 m).2.1
  have ht : w (t T) ≤ c^n * w (t Q) := formal_scaled_bound v W m h₁ Q hq n
  unfold formalScaled
  rw [pow_succ',mul_smul,pow_succ' (m:L),show t (m • T)/((m:L)*(m:L)^n)-t T/(m:L)^n =
    (t (m • T)-m • t T)/(m:L)^(n+1) by rw [nsmul_eq_mul]; field_simp; ring,
    map_div₀,map_pow,div_le_iff₀ (pow_pos hm _)]
  apply h.trans
  calc
    w (t T)^2 ≤ (c^n * w (t Q))^2 := pow_le_pow_left₀ zero_le ht _
    _ ≤ (c^n * c^2) * (c^n * w (t Q)) := by
      rw [pow_two]
      exact mul_le_mul' (mul_le_mul' le_rfl hq.2) le_rfl
    _ = _ := by simp only [pow_succ' c n,pow_two c]; ac_rfl

include hm h₁ in
theorem formal_scaled_add (Q R : P) (hq : Q ∈ U) (hr : R ∈ U) (n : ℕ) :
    w (formalScaled v W m (Q+R) n - (formalScaled v W m Q n + formalScaled v W m R n)) ≤ c^n := by
  have h := (formal_chart_add A W _ _ ((U).nsmul_mem hq (m^n)).1 ((U).nsmul_mem hr (m^n)).1).2.1
  have hq' := formal_scaled_bound v W m h₁ Q hq n
  have hr' := formal_scaled_bound v W m h₁ R hr n
  have hc : c^2 ≤ 1 := pow_le_one₀ hm.le h₁.le
  unfold formalScaled
  rw [smul_add,←add_div,←sub_div,map_div₀,map_pow,div_le_iff₀ (pow_pos hm _),←pow_two]
  exact h.trans (pow_le_pow_left₀ zero_le (max_le
    (hq'.trans (mul_le_of_le_one_right zero_le (hq.2.trans hc)))
    (hr'.trans (mul_le_of_le_one_right zero_le (hr.2.trans hc)))) _)

end SelmerRank.HigherRecord
