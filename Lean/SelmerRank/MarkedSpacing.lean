import SelmerRank.MarkedCharts
import SelmerRank.RegularMoment

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def spacingAlpha (n m : ℕ) : ℝ := (n:ℝ)/((n:ℝ)-(m:ℝ))

theorem spacingAlpha_pos {n m : ℕ} (hm : m < n) : 0 < spacingAlpha n m := by
  unfold spacingAlpha
  have h : (m:ℝ) < n := by exact_mod_cast hm
  exact div_pos ((Nat.cast_nonneg m).trans_lt h) (sub_pos.mpr h)

/-- The particular inequality H eq:lambda on the four finite-place charts.
The manuscript takes m=1 and the coefficient of the local log distance
is n-m. The graph with just the marked boundary gives m=2. Its derivation from
the double blowup and the general Vojta inequality is a separate obligation. -/
def ChartDiagonalInequality (v : FinitePrime K) (n m : ℕ) (τ : ℝ) : Prop :=
  ∃ (f : MvPolynomial (Fin n) K) (C : ℝ), f ≠ 0 ∧
    ∀ (x : Fin n → K) (c : MarkedChart),
      (∀ i, x i ≠ 0 ∧ x i ≠ 1 ∧ markedChart v (x i) = c) →
      MvPolynomial.eval x f ≠ 0 →
      ∀ k : ℕ, (∀ i, k ≤ integralOrder v (chartCoordinate c (x i))) →
        (∃ i, integralOrder v (chartCoordinate c (x i)) = k) →
        ∃ i j, let d := FinitePlace.mk v (chartCoordinate c (x i)-chartCoordinate c (x j))
          0 < d ∧ ((n:ℝ)-(m:ℝ)) * Real.log (primeNorm v ^ (-(k:ℤ))/d) ≤
            (∑ i, Real.log (spacingHeight τ (x i) * Height.mulHeight₁ (x i)^(-τ))) + C

theorem separation_of_chartDiagonal (v : FinitePrime K) {n m : ℕ} (hm : m < n)
    {τ : ℝ} (hτ : 0 < τ) (h : ChartDiagonalInequality v n m τ) :
    ∃ (f : MvPolynomial (Fin n) K) (b : ℝ), f ≠ 0 ∧ 0 < b ∧
      ∀ (Y : ℝ) (x : Fin n → K) (c : MarkedChart),
        (∀ i, x i ≠ 0 ∧ x i ≠ 1 ∧ markedChart v (x i) = c ∧ spacingHeight τ (x i) ≤ Y) →
        MvPolynomial.eval x f ≠ 0 →
        ∀ k : ℕ, (∀ i, k ≤ integralOrder v (chartCoordinate c (x i))) →
          (∃ i, integralOrder v (chartCoordinate c (x i)) = k) →
          ∃ i j, b*Y^(-spacingAlpha n m)*primeNorm v ^ ((k:ℝ)*(spacingAlpha n m*τ)) ≤
            primeNorm v ^ k * FinitePlace.mk v (chartCoordinate c (x i)-chartCoordinate c (x j)) := by
  obtain ⟨f,C,hf,h⟩ := h
  let β := spacingAlpha n m
  let D := chartHeightConstant K
  let B := -β*τ*Real.log D-C/((n:ℝ)-(m:ℝ))
  refine ⟨f,Real.exp B,hf,Real.exp_pos _,?_⟩
  intro Y x c hx hne k hk hke
  obtain ⟨i,j,hd,hl⟩ := h x c (fun i => ⟨(hx i).1,(hx i).2.1,(hx i).2.2.1⟩) hne k hk hke
  let q := primeNorm v
  let d := FinitePlace.mk v (chartCoordinate c (x i)-chartCoordinate c (x j))
  have hq : 0 < q := primeNorm_pos v
  have hD : 0 < D := zero_lt_one.trans_le chartHeightConstant_one_le
  have hY : 0 < Y := (spacingHeight_pos τ (x i)).trans_le (hx i).2.2.2
  have hmn : (m:ℝ) < n := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ)-(m:ℝ) := sub_pos.mpr hmn
  have hβ : β*((n:ℝ)-(m:ℝ)) = n := div_mul_cancel₀ _ hn'.ne'
  have hp (a : Fin n) : (k:ℝ)*Real.log q ≤ Real.log D+Real.log (Height.mulHeight₁ (x a)) := by
    have hh := chart_order_height v (k := k) ⟨(hx a).1,(hx a).2.1⟩ (by rw [(hx a).2.2.1]; exact hk a)
    have hlog := Real.log_le_log (pow_pos hq k) hh
    rw [Real.log_pow,Real.log_mul hD.ne' (Height.mulHeight₁_pos _).ne'] at hlog
    exact hlog
  have hs : (∑ a, Real.log (spacingHeight τ (x a)*Height.mulHeight₁ (x a)^(-τ))) ≤
      (n:ℝ)*(Real.log Y + τ*Real.log D - τ*(k:ℝ)*Real.log q) := by
    rw [show (n:ℝ)*(Real.log Y + τ*Real.log D - τ*(k:ℝ)*Real.log q) =
      ∑ _a : Fin n, (Real.log Y + τ*Real.log D - τ*(k:ℝ)*Real.log q) by
      simp [Finset.sum_const,nsmul_eq_mul]; ring]
    apply Finset.sum_le_sum
    intro a _
    rw [Real.log_mul (spacingHeight_pos _ _).ne' (Real.rpow_pos_of_pos (Height.mulHeight₁_pos _) _).ne',
      Real.log_rpow (Height.mulHeight₁_pos _)]
    have hW := Real.log_le_log (spacingHeight_pos _ _) (hx a).2.2.2
    have hh := mul_le_mul_of_nonneg_left (hp a) hτ.le
    linarith
  change 0 < d at hd
  change ((n:ℝ)-(m:ℝ))*Real.log (q^(-(k:ℤ))/d) ≤ _ at hl
  rw [Real.log_div (zpow_ne_zero _ hq.ne') hd.ne',Real.log_zpow] at hl
  push_cast at hl
  have hineq : ((n:ℝ)-(m:ℝ))*(Real.log d + (k:ℝ)*Real.log q) ≥
      - (n:ℝ)*(Real.log Y+τ*Real.log D-τ*(k:ℝ)*Real.log q)-C := by nlinarith
  refine ⟨i,j,?_⟩
  change Real.exp B * Y^(-β)*q^((k:ℝ)*(β*τ)) ≤ q^k*d
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hY _).ne')
    (Real.rpow_pos_of_pos hq _).ne',Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hY _).ne',
    Real.log_exp,Real.log_rpow hY,Real.log_rpow hq,Real.log_mul (pow_ne_zero _ hq.ne') hd.ne',
    Real.log_pow]
  apply le_of_mul_le_mul_right _ hn'
  dsimp [B]
  have hC : C/((n:ℝ)-(m:ℝ))*((n:ℝ)-(m:ℝ)) = C := div_mul_cancel₀ _ hn'.ne'
  calc
    _ = -(n:ℝ)*(Real.log Y+τ*Real.log D-τ*(k:ℝ)*Real.log q)-C := by
      calc
        _ = -(β*((n:ℝ)-(m:ℝ)))*(Real.log Y+τ*Real.log D-τ*(k:ℝ)*Real.log q)
            -C/((n:ℝ)-(m:ℝ))*((n:ℝ)-(m:ℝ)) := by ring
        _ = _ := by rw [hβ,hC]
    _ ≤ _ := by simpa [mul_comm,add_comm] using hineq

end SelmerRank
