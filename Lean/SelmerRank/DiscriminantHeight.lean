import SelmerRank.HeightComparison

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem contentIdeal_ne_zero (p : Pair K) : contentIdeal p ≠ 0 := by
  intro h
  have hp := orderProduct_pos (contentOrder · p) (contentOrder_cofinite p)
  rw [← contentIdeal_norm, h, map_zero, Rat.cast_zero] at hp
  exact (lt_irrefl _ hp)

theorem contentIdeal_scale (p q : Pair K) (h : (scale K 2).r p q) :
    ∃ u : Kˣ, contentIdeal q =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K) * contentIdeal p := by
  obtain ⟨u,rfl⟩ := scale_eq_twistPair h
  refine ⟨u,?_⟩
  have hn : FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K) ≠ 0 := by
    simp [u.ne_zero]
  conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' _
    (contentIdeal_ne_zero (twistPair (u^2) p))]
  conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' _
    (mul_ne_zero hn (contentIdeal_ne_zero p))]
  apply finprod_congr
  intro v
  rw [FractionalIdeal.count_mul _ _ hn (contentIdeal_ne_zero p), contentIdeal_count,
    contentIdeal_count, ← ordPrime_eq_count,contentOrder_twistPair_sq, add_comm]

/-- The product formula, with the finite factors given by integer valuations. -/
theorem arch_product_eq_orderProduct {x : K} (hx : x ≠ 0) :
    (∏ v : InfinitePlace K, v x ^ v.mult) = orderProduct (fun v => coeffOrder v x) := by
  have hp := NumberField.prod_abs_eq_one hx
  rw [← finprod_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K := K)).symm] at hp
  change (∏ v : InfinitePlace K, v x ^ v.mult) *
    (∏ᶠ v : FinitePrime K, NumberField.FinitePlace.mk v x) = 1 at hp
  simp_rw [finitePlace_eq_zpow _ hx] at hp
  change _ * orderProduct (fun v => -coeffOrder v x) = 1 at hp
  have he : (fun v : FinitePrime K => -coeffOrder v x) =
      (fun v => coeffOrder v x * (-1)) := by funext v; ring
  rw [he,orderProduct_int_mul _ _ (coeffOrder_cofinite x), zpow_neg_one] at hp
  have hn := (orderProduct_pos (coeffOrder · x) (coeffOrder_cofinite x)).ne'
  apply (mul_left_inj' (inv_ne_zero hn)).mp
  rw [hp, mul_inv_cancel₀ hn]

def archDiscriminantRatio (p : Pair K) : ℝ :=
  ∏ v : InfinitePlace K,
    (v (shortCurve p).Δ / max (v p.val.1 ^ 3) (v p.val.2 ^ 2)) ^ v.mult

theorem archDiscriminantRatio_pos (p : Pair K) : 0 < archDiscriminantRatio p := by
  have hd : (shortCurve p).Δ ≠ 0 := (shortCurve p).Δ'.ne_zero
  apply Finset.prod_pos
  intro v _
  apply pow_pos (div_pos (InfinitePlace.pos_iff.mpr hd) _)
  by_cases ha : p.val.1 = 0
  · have hb : p.val.2 ≠ 0 := fun h => p.property (by simp [ha,h])
    exact (pow_pos (InfinitePlace.pos_iff.mpr hb) _).trans_le (le_max_right _ _)
  · exact (pow_pos (InfinitePlace.pos_iff.mpr ha) _).trans_le (le_max_left _ _)

theorem archDiscriminantRatio_le (p : Pair K) :
    archDiscriminantRatio p ≤ (496:ℝ)^Module.finrank ℚ K := by
  unfold archDiscriminantRatio
  rw [← InfinitePlace.sum_mult_eq (K := K), ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro v _
    exact pow_nonneg (div_nonneg (v.val.nonneg _) (le_max_of_le_left (pow_nonneg (v.val.nonneg _) _))) _
  · intro v _
    apply pow_le_pow_left₀
    · exact div_nonneg (v.val.nonneg _) (le_max_of_le_left (pow_nonneg (v.val.nonneg _) _))
    · have hm : 0 < max (v p.val.1 ^ 3) (v p.val.2 ^ 2) := by
        by_cases ha : p.val.1 = 0
        · have hb : p.val.2 ≠ 0 := fun h => p.property (by simp [ha,h])
          exact (pow_pos (InfinitePlace.pos_iff.mpr hb) _).trans_le (le_max_right _ _)
        · exact (pow_pos (InfinitePlace.pos_iff.mpr ha) _).trans_le (le_max_left _ _)
      apply (div_le_iff₀ hm).mpr
      rw [shortCurve_discriminant,map_mul]
      change v.val (-(16:K)) * _ ≤ _
      rw [v.val.map_neg]
      have ha := v.val.add_le (4*p.val.1^3) (27*p.val.2^2)
      change v (4*p.val.1^3+27*p.val.2^2) ≤ v (4*p.val.1^3) + v (27*p.val.2^2) at ha
      simp only [map_mul,map_pow] at ha
      have hc₁ : v (4:K) ≤ 4 := by exact_mod_cast (v.map_natCast 4).le
      have hc₂ : v (27:K) ≤ 27 := by exact_mod_cast (v.map_natCast 27).le
      have hc₃ : v (16:K) ≤ 16 := by exact_mod_cast (v.map_natCast 16).le
      have h₁ := mul_le_mul hc₁ (le_max_left (v p.val.1^3) (v p.val.2^2))
        (pow_nonneg (v.val.nonneg _) _) (by norm_num : (0:ℝ) ≤ 4)
      have h₂ := mul_le_mul hc₂ (le_max_right (v p.val.1^3) (v p.val.2^2))
        (pow_nonneg (v.val.nonneg _) _) (by norm_num : (0:ℝ) ≤ 27)
      have hh : v (4*p.val.1^3+27*p.val.2^2) ≤
          31 * max (v p.val.1^3) (v p.val.2^2) := by linarith
      change v (16:K) * v (4*p.val.1^3+27*p.val.2^2) ≤ _
      exact (mul_le_mul hc₃ hh (v.val.nonneg _) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

theorem correctedHeight_mul_archRatio (p : Pair K) :
    correctedHeight (Quotient.mk (scale K 2) p) * archDiscriminantRatio p =
      orderProduct (fun v => primitiveDisc v (Quotient.mk (scale K 2) p)) := by
  have hd : (shortCurve p).Δ ≠ 0 := (shortCurve p).Δ'.ne_zero
  have he : archHeight p * archDiscriminantRatio p =
      ∏ v : InfinitePlace K, v (shortCurve p).Δ ^ v.mult := by
    unfold archHeight archDiscriminantRatio
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [← mul_pow, mul_div_cancel₀]
    by_cases ha : p.val.1 = 0
    · have hb : p.val.2 ≠ 0 := fun h => p.property (by simp [ha,h])
      exact ((pow_pos (InfinitePlace.pos_iff.mpr hb) _).trans_le (le_max_right _ _)).ne'
    · exact ((pow_pos (InfinitePlace.pos_iff.mpr ha) _).trans_le (le_max_left _ _)).ne'
  rw [correctedHeight_eq_orders, mul_right_comm, he,
    arch_product_eq_orderProduct hd, ← orderProduct_add _ _ (coeffOrder_cofinite _)
      ((contentOrder_cofinite p).mono fun v h => by simp [h])]
  apply congrArg orderProduct
  funext v
  change coeffOrder v (shortCurve p).Δ + -12 * contentOrder v p =
    ordPrime K v (shortCurve p).Δ' - 12 * contentOrder v p
  rw [show (shortCurve p).Δ = ((shortCurve p).Δ' : K) from rfl,coeffOrder_unit]
  ring

end SelmerRank
