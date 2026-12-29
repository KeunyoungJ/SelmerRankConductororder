import SelmerRank.ValuationSpacing

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

inductive MarkedChart
  | zero
  | one
  | infinity
  | other
deriving DecidableEq

instance : Fintype MarkedChart where
  elems := {.zero,.one,.infinity,.other}
  complete c := by cases c <;> simp

def markedChart (v : FinitePrime K) (u : K) : MarkedChart :=
  if v.valuation K u < 1 then .zero else
  if 1 < v.valuation K u then .infinity else
  if v.valuation K (1-u) < 1 then .one else .other

omit [NumberField K] in
def chartCoordinate (c : MarkedChart) (u : K) : K :=
  match c with
  | .zero => u
  | .one => 1-u
  | .infinity => u⁻¹
  | .other => u

omit [NumberField K] in
theorem chartCoordinate_injective (c : MarkedChart) :
    Function.Injective (chartCoordinate c : K → K) := by
  cases c <;> simp [chartCoordinate,Function.Injective]

private theorem valuation_one_sub_eq_one (v : FinitePrime K) {u : K}
    (hu : v.valuation K u < 1) : v.valuation K (1-u) = 1 := by
  refine le_antisymm ((v.valuation K).map_sub_le (by simp) hu.le) (le_of_not_gt ?_)
  intro h
  have he := (v.valuation K).map_add (1-u) u
  rw [sub_add_cancel,map_one] at he
  exact (max_lt h hu).not_ge he

theorem markedChart_coordinate (v : FinitePrime K) {u : K} (hu : u ≠ 0 ∧ u ≠ 1) :
    let t := chartCoordinate (markedChart v u) u
    t ≠ 0 ∧ v.valuation K t ≤ 1 ∧ v.valuation K (1-t) = 1 := by
  by_cases h₀ : v.valuation K u < 1
  · exact ⟨by simpa [markedChart,h₀,chartCoordinate] using hu.1,
      by simpa [markedChart,h₀,chartCoordinate] using h₀.le,
      by simpa [markedChart,h₀,chartCoordinate] using valuation_one_sub_eq_one v h₀⟩
  · by_cases hinf : 1 < v.valuation K u
    · have hi : v.valuation K u⁻¹ < 1 := by
        rw [map_inv₀,inv_lt_one₀ (zero_lt_one.trans hinf)]
        exact hinf
      simp only [markedChart,h₀,hinf,ite_false,ite_true,chartCoordinate]
      exact ⟨inv_ne_zero hu.1,hi.le,valuation_one_sub_eq_one v hi⟩
    · have hunit : v.valuation K u = 1 := le_antisymm (le_of_not_gt hinf) (le_of_not_gt h₀)
      by_cases h₁ : v.valuation K (1-u) < 1
      · simp only [markedChart,h₀,hinf,h₁,ite_false,ite_true,chartCoordinate]
        refine ⟨sub_ne_zero.mpr hu.2.symm,h₁.le,?_⟩
        rwa [show 1-(1-u) = u by ring]
      · simp only [markedChart,h₀,hinf,h₁,ite_false,chartCoordinate]
        exact ⟨hu.1,hunit.le,le_antisymm ((v.valuation K).map_sub_le (by simp) hunit.le)
          (le_of_not_gt h₁)⟩

def chartHeightConstant (K : Type) [Field K] [NumberField K] : ℝ :=
  (2:ℝ)^Height.totalWeight K

theorem chartHeightConstant_one_le : 1 ≤ chartHeightConstant K := by
  unfold chartHeightConstant
  exact one_le_pow₀ (by norm_num)

theorem chartCoordinate_height (c : MarkedChart) (u : K) :
    Height.mulHeight₁ (chartCoordinate c u) ≤ chartHeightConstant K * Height.mulHeight₁ u := by
  have h := le_mul_of_one_le_left (Height.mulHeight₁_nonneg u)
    (chartHeightConstant_one_le (K := K))
  cases c with
  | zero => exact h
  | one =>
    simpa [chartCoordinate,chartHeightConstant] using Height.mulHeight₁_sub_le (1:K) u
  | infinity => simpa [chartCoordinate,Height.mulHeight₁_inv] using h
  | other => exact h

theorem chart_order_height (v : FinitePrime K) {u : K} (hu : u ≠ 0 ∧ u ≠ 1)
    {k : ℕ} (hk : k ≤ integralOrder v (chartCoordinate (markedChart v u) u)) :
    primeNorm v ^ k ≤ chartHeightConstant K * Height.mulHeight₁ u := by
  let t := chartCoordinate (markedChart v u) u
  have ht := markedChart_coordinate v hu
  change t ≠ 0 ∧ v.valuation K t ≤ 1 ∧ _ at ht
  have he := valuation_eq_integralOrder v ht.1 ht.2.1
  rw [valuation_eq_exp_coeffOrder v ht.1] at he
  have hc : coeffOrder v t = (integralOrder v t : ℤ) := by
    have h := WithZero.exp_injective he
    omega
  have hh := positive_product_le_height t ht.1 {v}
  rw [Finset.prod_singleton,hc,max_eq_left (Int.natCast_nonneg _),zpow_natCast] at hh
  exact (pow_le_pow_right₀ (primeNorm_one_le v) hk).trans
    (hh.trans (chartCoordinate_height _ u))

end SelmerRank
