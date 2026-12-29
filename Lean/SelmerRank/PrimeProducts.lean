import SelmerRank.PlaceHeight

set_option autoImplicit false
noncomputable section
open Filter
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- The multiplicative norm of a finite vector of integer prime exponents. -/
def orderProduct (f : FinitePrime K → ℤ) : ℝ :=
  ∏ᶠ v, primeNorm v ^ f v

theorem orderProduct_eq_prod (f : FinitePrime K → ℤ) (S : Finset (FinitePrime K))
    (hS : ∀ v, v ∉ S → f v = 0) :
    orderProduct f = ∏ v ∈ S, primeNorm v ^ f v := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra h
  exact hv (by simp [hS v h])

theorem orderProduct_pos (f : FinitePrime K → ℤ)
    (hf : ∀ᶠ v in cofinite, f v = 0) : 0 < orderProduct f := by
  let S := (eventually_cofinite.mp hf).toFinset
  rw [orderProduct_eq_prod f S (fun v hv => by
    by_contra he
    exact hv ((eventually_cofinite.mp hf).mem_toFinset.mpr he))]
  exact Finset.prod_pos fun v _ => zpow_pos (primeNorm_pos v) _

theorem orderProduct_add (f g : FinitePrime K → ℤ)
    (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    orderProduct (fun v => f v + g v) = orderProduct f * orderProduct g := by
  have h₁ : (fun v => primeNorm v ^ f v).HasFiniteMulSupport :=
    (eventually_cofinite.mp hf).subset (fun v hv he => hv (by simp [he]))
  have h₂ : (fun v => primeNorm v ^ g v).HasFiniteMulSupport :=
    (eventually_cofinite.mp hg).subset (fun v hv he => hv (by simp [he]))
  unfold orderProduct
  simp_rw [zpow_add₀ (primeNorm_pos _).ne']
  exact finprod_mul_distrib h₁ h₂

theorem orderProduct_int_mul (f : FinitePrime K → ℤ) (n : ℤ)
    (hf : ∀ᶠ v in cofinite, f v = 0) :
    orderProduct (fun v => f v*n) = orderProduct f ^ n := by
  let S := (eventually_cofinite.mp hf).toFinset
  have hz : ∀ v, v ∉ S → f v = 0 := fun v hv => by
    by_contra he
    exact hv ((eventually_cofinite.mp hf).mem_toFinset.mpr he)
  rw [orderProduct_eq_prod _ S (fun v hv => by simp [hz v hv]), orderProduct_eq_prod _ S hz,
    ← Finset.prod_zpow]
  exact Finset.prod_congr rfl (fun v _ => zpow_mul (primeNorm v) (f v) n)

theorem orderProduct_mono (f g : FinitePrime K → ℤ)
    (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) :
    orderProduct f ≤ orderProduct g := by
  let S := (eventually_cofinite.mp hf).toFinset ∪ (eventually_cofinite.mp hg).toFinset
  have hz₁ : ∀ v, v ∉ S → f v = 0 := fun v hv => by
    by_contra he
    exact hv (Finset.mem_union_left _ ((eventually_cofinite.mp hf).mem_toFinset.mpr he))
  have hz₂ : ∀ v, v ∉ S → g v = 0 := fun v hv => by
    by_contra he
    exact hv (Finset.mem_union_right _ ((eventually_cofinite.mp hg).mem_toFinset.mpr he))
  rw [orderProduct_eq_prod _ S hz₁, orderProduct_eq_prod _ S hz₂]
  exact Finset.prod_le_prod₀ (fun v _ => zpow_nonneg (primeNorm_pos v).le _)
    (fun v _ => zpow_le_zpow_right₀ (primeNorm_one_le v) (h v))

/-- A norm product over a finite set is the order product of its indicator. -/
theorem orderProduct_indicator (S : Finset (FinitePrime K)) (f : FinitePrime K → ℤ) :
    orderProduct (fun v => if v ∈ S then f v else 0) = ∏ v ∈ S, primeNorm v ^ f v := by
  rw [orderProduct_eq_prod _ S (fun v hv => by simp [hv])]
  exact Finset.prod_congr rfl (fun v hv => by simp [hv])

theorem orderProduct_negative_le_height {x : K} (hx : x ≠ 0) :
    orderProduct (fun v => max (-coeffOrder v x) 0) ≤ Height.mulHeight₁ x := by
  rw [orderProduct_eq_prod _ (coeffSupport x) (fun v hv => by
    have he : coeffOrder v x = 0 := by simpa using hv
    simp [he])]
  exact negative_product_le_height x hx _

theorem orderProduct_positive_le_height {x : K} (hx : x ≠ 0) :
    orderProduct (fun v => max (coeffOrder v x) 0) ≤ Height.mulHeight₁ x := by
  rw [orderProduct_eq_prod _ (coeffSupport x) (fun v hv => by
    have he : coeffOrder v x = 0 := by simpa using hv
    simp [he])]
  exact positive_product_le_height x hx _

end SelmerRank
