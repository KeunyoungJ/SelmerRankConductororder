import SelmerRank.UnitMultiplicity
import SelmerRank.ClassLocalData

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter WeierstrassCurve
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem fractionalIdeal_eq_of_counts {I J : NFFractionalIdeal K}
    (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v : FinitePrime K, FractionalIdeal.count K v I = FractionalIdeal.count K v J) : I = J := by
  conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI]
  conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v => by rw [h v]

theorem fractionalIdeal_le_one_of_counts {I : NFFractionalIdeal K}
    (hI : I ≠ 0) (h : ∀ v : FinitePrime K, 0 ≤ FractionalIdeal.count K v I) : I ≤ 1 := by
  let S := (eventually_cofinite.mp (FractionalIdeal.finite_factors I)).toFinset
  have hs (v : FinitePrime K) (hv : v ∉ S) : FractionalIdeal.count K v I = 0 := by
    by_contra hn
    exact hv ((eventually_cofinite.mp (FractionalIdeal.finite_factors I)).mem_toFinset.mpr hn)
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
      intro v hv
      by_contra hn
      exact hv (by simp [hs v hn]))]
  apply Finset.prod_le_one
  intro v hv
  rw [← Int.toNat_of_nonneg (h v),zpow_natCast]
  exact pow_le_one' FractionalIdeal.coeIdeal_le_one _

theorem fractionalIdeal_le_iff_counts {I J : NFFractionalIdeal K}
    (hI : I ≠ 0) (hJ : J ≠ 0) :
    I ≤ J ↔ ∀ v : FinitePrime K, FractionalIdeal.count K v J ≤ FractionalIdeal.count K v I := by
  constructor
  · intro h v
    exact FractionalIdeal.count_mono K v hI h
  · intro h
    have hh : I * J⁻¹ ≤ 1 := by
      apply fractionalIdeal_le_one_of_counts (mul_ne_zero hI (inv_ne_zero hJ))
      intro v
      rw [FractionalIdeal.count_mul K v hI (inv_ne_zero hJ),FractionalIdeal.count_inv]
      linarith only [h v]
    have := mul_le_mul_right hh J
    rw [mul_left_comm J I, mul_inv_cancel₀ hJ,mul_one,mul_one] at this
    exact this

/-- An integral-content model lies in the lattice a⁴ × a⁶ iff its
content is divisible by a. The convention at zero uses actual membership. -/
theorem pair_integral_iff_content (p : Pair K) (a : IntegralContent K) :
    (p.val.1 ∈ ((a.val^4 : Ideal (𝓞 K)) : NFFractionalIdeal K) ∧
      p.val.2 ∈ ((a.val^6 : Ideal (𝓞 K)) : NFFractionalIdeal K)) ↔
    contentIdeal p ≤ (a.val : NFFractionalIdeal K) := by
  let A : NFFractionalIdeal K := a.val
  have hA : A ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr (nonZeroDivisors.ne_zero a.property)
  have hcoeff (x : K) (hx : x ≠ 0) (n : ℕ) :
      x ∈ (A^n : NFFractionalIdeal K) ↔
        ∀ v : FinitePrime K, n * FractionalIdeal.count K v A ≤ coeffOrder v x := by
    rw [← FractionalIdeal.spanSingleton_le_iff_mem,
      fractionalIdeal_le_iff_counts (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (pow_ne_zero _ hA)]
    simp_rw [FractionalIdeal.count_pow,coeffOrder,dite_eq_right hx,ordPrime_eq_count]
    rfl
  rw [fractionalIdeal_le_iff_counts (contentIdeal_ne_zero p) hA]
  simp only [FractionalIdeal.coeIdeal_pow,contentIdeal_count]
  by_cases h₁ : p.val.1 = 0
  · have h₂ : p.val.2 ≠ 0 := fun h => p.property (by simp [h₁,h])
    rw [h₁,iff_true_intro (FractionalIdeal.zero_mem _),true_and,hcoeff p.val.2 h₂]
    constructor <;> intro h v <;> have hh := h v <;> simp [contentOrder,weightedOrder,h₁,h₂] at * <;> omega
  · by_cases h₂ : p.val.2 = 0
    · rw [h₂,iff_true_intro (FractionalIdeal.zero_mem _),and_true,hcoeff p.val.1 h₁]
      constructor <;> intro h v <;> have hh := h v <;> simp [contentOrder,weightedOrder,h₁,h₂] at * <;> omega
    · rw [hcoeff p.val.1 h₁,hcoeff p.val.2 h₂]
      constructor
      · rintro ⟨hA,hB⟩ v
        rw [contentOrder_regular v p h₁ h₂]
        exact le_min (by have h := hA v; norm_num at h; omega)
          (by have h := hB v; norm_num at h; omega)
      · intro h
        constructor <;> intro v <;> have hv := h v <;> rw [contentOrder_regular v p h₁ h₂] at hv <;>
          simp only [le_min_iff] at hv <;> norm_num <;> omega

theorem exists_excess_content (p : Pair K) (a : IntegralContent K)
    (h : contentIdeal p ≤ (a.val : NFFractionalIdeal K)) :
    ∃ c : IntegralContent K, contentIdeal p =
      (a.val : NFFractionalIdeal K) * (c.val : NFFractionalIdeal K) := by
  let A : NFFractionalIdeal K := a.val
  have hA : A ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero a.property)
  have hh : contentIdeal p * A⁻¹ ≤ 1 := by
    have hh := mul_le_mul_right h A⁻¹
    change A⁻¹*contentIdeal p ≤ A⁻¹*A at hh
    rw [inv_mul_cancel₀ hA,mul_comm] at hh
    exact hh
  obtain ⟨c,hc⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hh
  have hcn : c ≠ 0 := by
    intro hz
    change c = ⊥ at hz
    rw [hz,FractionalIdeal.coeIdeal_bot] at hc
    exact mul_ne_zero (contentIdeal_ne_zero p) (inv_ne_zero hA) hc.symm
  refine ⟨⟨c,mem_nonZeroDivisors_iff_ne_zero.mpr hcn⟩,?_⟩
  change _ = A * (c:NFFractionalIdeal K)
  rw [hc,mul_comm A,mul_assoc,inv_mul_cancel₀ hA,mul_one]

end SelmerRank
