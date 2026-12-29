import SelmerRank.HigherMattuckLog

/-! Successive correction of parameters using the formal logarithm. -/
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

include hm h₁ in
theorem formal_log_approx (hE : (W.map (A).subtype).IsElliptic) (z : L) (hz : w z ≤ c^2)
    (n : ℕ) : ∃ Q : U, w (z - formalLogHom v W m hm h₁ Q) ≤ c^n*c^2 := by
  let D := formalLogHom v W m hm h₁
  induction n with
  | zero => exact ⟨0,by rw [map_zero,sub_zero,pow_zero,one_mul]; exact hz⟩
  | succ n ih =>
    obtain ⟨Q,hq⟩ := ih
    have hc : w (z-D Q) ≤ c^2 := hq.trans (mul_le_of_le_one_left zero_le (pow_le_one₀ hm.le h₁.le))
    obtain ⟨R,hR,he⟩ := formal_chart_surjective v W hE (z-D Q)
      (hc.trans_lt (pow_lt_one₀ hm.le h₁ (by decide : (2:ℕ) ≠ 0)))
    let S : U := ⟨R,hR,he ▸ hc⟩
    refine ⟨Q+S,?_⟩
    rw [map_add,show z-(D Q+D S) = -(D S-(z-D Q)) by ring,Valuation.map_neg]
    have hs := formal_log_close v W m hm h₁ S
    change w (D S - t R) ≤ c * w (t R) at hs
    rw [he] at hs
    rw [pow_succ' c n,mul_assoc]
    exact hs.trans (mul_le_mul' le_rfl hq)


end SelmerRank.HigherRecord
