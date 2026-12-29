import SelmerRank.MomentKey
import Mathlib.NumberTheory.NumberField.ProductFormula

set_option autoImplicit false
noncomputable section
open NumberField Filter IsDedekindDomain
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem primeNorm_pos (v : FinitePrime K) : 0 < primeNorm v :=
  zero_lt_one.trans_le (primeNorm_one_le v)

theorem coeffOrder_unit (v : FinitePrime K) (x : Kˣ) :
    coeffOrder v (x : K) = ordPrime K v x := by
  simp [coeffOrder,x.ne_zero]

theorem coeffOrder_mul (v : FinitePrime K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    coeffOrder v (x*y) = coeffOrder v x + coeffOrder v y := by
  rw [coeffOrder, dite_eq_right (mul_ne_zero hx hy)]
  have he : Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy :=
    Units.ext rfl
  rw [he, ordPrime_mul, coeffOrder, dite_eq_right hx, coeffOrder, dite_eq_right hy]

theorem coeffOrder_pow (v : FinitePrime K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    coeffOrder v (x^n) = n * coeffOrder v x := by
  rw [coeffOrder, dite_eq_right (pow_ne_zero n hx)]
  have he : Units.mk0 (x^n) (pow_ne_zero n hx) = (Units.mk0 x hx)^n := Units.ext rfl
  rw [he, ordPrime_pow, coeffOrder, dite_eq_right hx]

theorem coeffOrder_inv (v : FinitePrime K) (x : K) :
    coeffOrder v x⁻¹ = - coeffOrder v x := by
  by_cases hx : x = 0
  · simp [hx, coeffOrder]
  · rw [coeffOrder, dite_eq_right (inv_ne_zero hx)]
    have he : Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ := Units.ext rfl
    rw [he, coeffOrder, dite_eq_right hx]
    simp [ordPrime,map_inv]

theorem coeffOrder_div (v : FinitePrime K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    coeffOrder v (x/y) = coeffOrder v x - coeffOrder v y := by
  rw [div_eq_mul_inv, coeffOrder_mul v hx (inv_ne_zero hy), coeffOrder_inv, sub_eq_add_neg]

@[simp] theorem coeffOrder_one (v : FinitePrime K) : coeffOrder v 1 = 0 := by
  change coeffOrder v ((1:Kˣ) : K) = 0
  rw [coeffOrder_unit]
  simp [ordPrime]

/-- The relative finite-place normalization uses the norm of the prime
ideal, rather than the residue characteristic. Only nonzero x is involved. -/
theorem finitePlace_eq_zpow (v : FinitePrime K) {x : K} (hx : x ≠ 0) :
    NumberField.FinitePlace.mk v x = primeNorm v ^ (-coeffOrder v x) := by
  rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((v.valuation K).ne_zero_iff.mpr hx),
    NNReal.coe_zpow]
  congr 1
  rw [coeffOrder, dite_eq_right hx, ordPrime, neg_neg]
  have he := v.valuationOfNeZero_eq (Units.mk0 x hx)
  change _ = v.valuation K x at he
  rw [← he]
  change (WithZero.exp (Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 x hx)))).log = _
  rw [WithZero.log_exp]

theorem coeffOrder_eq_zero_of_not_mem (v : FinitePrime K) {x : 𝓞 K}
    (hx : x ∉ v.asIdeal) :
    coeffOrder v (algebraMap (𝓞 K) K x) = 0 := by
  have hx' : x ≠ 0 := fun he => hx (he ▸ v.asIdeal.zero_mem)
  have h := v.valuation_lt_one_iff_mem (K := K) (r := x)
  have hval : v.valuation K (algebraMap (𝓞 K) K x) = 1 := by
    apply le_antisymm
    · exact v.valuation_le_one x
    · exact le_of_not_gt (fun hlt => hx (h.mp hlt))
  have ha : algebraMap (𝓞 K) K x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hx'
  rw [coeffOrder, dite_eq_right ha, ordPrime]
  have he := v.valuationOfNeZero_eq (Units.mk0 (algebraMap (𝓞 K) K x) ha)
  change _ = v.valuation K (algebraMap (𝓞 K) K x) at he
  rw [hval] at he
  have he' : v.valuationOfNeZero (Units.mk0 (algebraMap (𝓞 K) K x) ha) = 1 := by
    exact WithZero.coe_injective (by simpa only [WithZero.coe_one] using he)
  simp [he']

theorem finitePlace_max_eq (v : FinitePrime K) {x : K} (hx : x ≠ 0) :
    max (NumberField.FinitePlace.mk v x) 1 = primeNorm v ^ max (-coeffOrder v x) 0 := by
  rw [finitePlace_eq_zpow v hx]
  by_cases h : coeffOrder v x ≤ 0
  · have he : (0:ℤ) ≤ -coeffOrder v x := by omega
    rw [max_eq_left he]
    exact max_eq_left (by simpa using
      (zpow_le_zpow_right₀ (primeNorm_one_le v) he))
  · have he : -coeffOrder v x ≤ (0:ℤ) := by omega
    rw [max_eq_right he,zpow_zero]
    exact max_eq_right (by simpa using
      (zpow_le_zpow_right₀ (primeNorm_one_le v) he))

noncomputable def coeffSupport (x : K) : Finset (FinitePrime K) :=
  (eventually_cofinite.mp (coeffOrder_cofinite x)).toFinset

@[simp] theorem mem_coeffSupport (x : K) (v : FinitePrime K) :
    v ∈ coeffSupport x ↔ coeffOrder v x ≠ 0 := Set.Finite.mem_toFinset _

/-- For any finite set, the negative valuation factors are bounded by
the multiplicative height. -/
theorem negative_product_le_height (x : K) (hx : x ≠ 0) (S : Finset (FinitePrime K)) :
    (∏ v ∈ S, primeNorm v ^ max (-coeffOrder v x) 0) ≤ Height.mulHeight₁ x := by
  let T := S ∪ coeffSupport x
  rw [NumberField.mulHeight₁_eq, ← finprod_comp_equiv
    (NumberField.FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  change _ ≤ _ * ∏ᶠ v : FinitePrime K, max (NumberField.FinitePlace.mk v x) 1
  simp_rw [finitePlace_max_eq _ hx]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) (by
    intro v hv
    by_contra hnot
    have he : coeffOrder v x = 0 := by
      by_contra hne
      exact hnot (Finset.mem_union_right _ ((mem_coeffSupport _ _).mpr hne))
    exact hv (by simp [he]))]
  calc
    _ ≤ ∏ v ∈ T, primeNorm v ^ max (-coeffOrder v x) 0 :=
      Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
        (fun v _ => zpow_nonneg (primeNorm_pos v).le _)
        (fun v _ _ => by
          have he : (0:ℤ) ≤ max (-coeffOrder v x) 0 := le_max_right _ _
          simpa using (zpow_le_zpow_right₀ (primeNorm_one_le v) he))
    _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun v _ =>
      zpow_nonneg (primeNorm_pos v).le _) (Finset.one_le_prod₀ fun v _ =>
        one_le_pow₀ (le_max_right _ _))

theorem positive_product_le_height (x : K) (hx : x ≠ 0) (S : Finset (FinitePrime K)) :
    (∏ v ∈ S, primeNorm v ^ max (coeffOrder v x) 0) ≤ Height.mulHeight₁ x := by
  have h := negative_product_le_height x⁻¹ (inv_ne_zero hx) S
  simpa only [Height.mulHeight₁_inv, coeffOrder_inv, neg_neg] using h

end SelmerRank
