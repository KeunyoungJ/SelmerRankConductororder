import SelmerRank.HigherMattuckScaled
import SelmerRank.HigherMattuckBall

/-! Construction of the formal logarithm by successive scaling. -/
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
theorem formal_log_limit (Q : P) (hq : Q ∈ U) :
    ∃ z : L, ∀ n, w (z - formalScaled v W m Q n) ≤ c^(n+1) * w (t Q) := by
  have hb (n : ℕ) : w (formalScaled v W m Q n) ≤ 1 := by
    unfold formalScaled
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos hm _)]
    exact (formal_scaled_bound v W m h₁ Q hq n).trans
      (mul_le_of_le_one_right zero_le ((formal_chart_small A W Q hq.1).1.le))
  let x (n : ℕ) : A := ⟨formalScaled v W m Q n,((A).valuation_le_one_iff _).mp (hb n)⟩
  let r (n : ℕ) := (m:L)^(n+1)*t Q
  have hr (n : ℕ) : w (r n) = c^(n+1)*w (t Q) := by simp only [r,map_mul,map_pow]
  have hc (n : ℕ) : w (r n) ≤ 1 := by
    rw [hr]
    exact (mul_le_of_le_one_right zero_le (formal_chart_small A W Q hq.1).1.le).trans
      (pow_le_one₀ hm.le h₁.le)
  have hd (n : ℕ) : w (r (n+1)) ≤ w (r n) := by
    rw [hr,hr,pow_succ c (n+1)]
    exact mul_le_mul' (mul_le_of_le_one_right zero_le h₁.le) le_rfl
  obtain ⟨y,hy⟩ := formal_sequence_ball v r hc hd x
    (fun n => (formal_scaled_step v W m hm h₁ Q hq n).trans_eq (hr n).symm)
  exact ⟨y,fun n => (hy n).trans_eq (hr n)⟩

include hm h₁ in
def formalLog (Q : U) := (formal_log_limit v W m hm h₁ Q.val Q.property).choose

include hm h₁ in
theorem formal_log_error (Q : U) (n : ℕ) :
    w (formalLog v W m hm h₁ Q-formalScaled v W m Q.val n) ≤ c^(n+1)*w (t Q.val) :=
  (formal_log_limit v W m hm h₁ Q.val Q.property).choose_spec n

include hm h₁ in
theorem formal_log_close (Q : U) :
    w (formalLog v W m hm h₁ Q-t Q.val) ≤ c*w (t Q.val) := by
  simpa [formalScaled] using formal_log_error v W m hm h₁ Q 0

include hm h₁ in
theorem formal_log_value (Q : U) : w (formalLog v W m hm h₁ Q) = w (t Q.val) := by
  have h := formal_log_close v W m hm h₁ Q
  by_cases hz : w (t Q.val) = 0
  · rw [hz,mul_zero] at h
    rw [(w).zero_iff.mp hz,sub_zero] at h
    exact (le_antisymm h zero_le).trans hz.symm
  have hl : w (formalLog v W m hm h₁ Q - t Q.val) < w (t Q.val) :=
    h.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr hz) h₁)
  rw [show formalLog v W m hm h₁ Q = (formalLog v W m hm h₁ Q - t Q.val) + t Q.val by ring]
  exact (w).map_add_eq_of_lt_right hl

include hm h₁ in
theorem formal_log_add (Q R : U) :
    formalLog v W m hm h₁ (Q+R) = formalLog v W m hm h₁ Q + formalLog v W m hm h₁ R := by
  apply sub_eq_zero.mp
  apply formal_power_zero v (m:L) _ h₁
  intro n
  let D := formalLog v W m hm h₁
  let F := fun q : U => formalScaled v W m q.val n
  have he (q : U) : w (D q-F q) ≤ c^n :=
    (formal_log_error v W m hm h₁ q n).trans ((mul_le_of_le_one_right zero_le
      (formal_chart_small A W _ q.property.1).1.le).trans (by
        rw [pow_succ]; exact mul_le_of_le_one_right zero_le h₁.le))
  change w (D (Q+R)-(D Q+D R)) ≤ _
  rw [show D (Q+R)-(D Q+D R) = (D (Q+R)-F (Q+R)) +
    (F (Q+R)-(F Q+F R)) - ((D Q-F Q)+(D R-F R)) by ring]
  exact (w).map_sub_le ((w).map_add_le (he _) (formal_scaled_add v W m hm h₁ _ _ Q.property R.property n))
    ((w).map_add_le (he _) (he _))

include hm h₁ in
def formalLogHom : U →+ L where
  toFun := formalLog v W m hm h₁
  map_zero' := by
    apply (w).zero_iff.mp
    rw [formal_log_value]
    exact map_zero _
  map_add' := formal_log_add v W m hm h₁

include hm h₁ in
theorem formal_log_injective : Function.Injective (formalLogHom v W m hm h₁) := by
  intro Q R e
  apply sub_eq_zero.mp
  have h : formalLog v W m hm h₁ (Q-R) = 0 := (map_sub (formalLogHom v W m hm h₁) Q R).trans (sub_eq_zero.mpr e)
  have he := formal_log_value v W m hm h₁ (Q-R)
  rw [h,map_zero] at he
  apply Subtype.ext
  by_contra hn
  exact (formal_chart_small A W _ (Q-R).property.1).2 hn ((w).zero_iff.mp he.symm)


end SelmerRank.HigherRecord
