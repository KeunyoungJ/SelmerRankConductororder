import SelmerRank.PrimeProducts
import Mathlib.RingTheory.FractionalIdeal.Norm

set_option autoImplicit false
noncomputable section
open Filter NumberField IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem weightedOrder_cofinite (p : Pair K) :
    ∀ᶠ v in cofinite, weightedOrder v p = 0 := by
  filter_upwards [coeffOrder_cofinite p.val.1, coeffOrder_cofinite p.val.2] with v h₁ h₂
  simp [weightedOrder,h₁,h₂]

theorem contentOrder_cofinite (p : Pair K) :
    ∀ᶠ v in cofinite, contentOrder v p = 0 := by
  filter_upwards [weightedOrder_cofinite p] with v h
  simp [contentOrder,h]

theorem primitiveMin_cofinite (E : IsoClass K) :
    ∀ᶠ v in cofinite, primitiveMin v E = 0 :=
  (primitiveOrders_cofinite E).mono fun _ h => h.1

theorem primitiveDisc_cofinite (E : IsoClass K) :
    ∀ᶠ v in cofinite, primitiveDisc v E = 0 :=
  (primitiveOrders_cofinite E).mono fun _ h => h.2

theorem minProduct_eq (E : IsoClass K) :
    (∏ v ∈ minSupport E, primeNorm v ^ (primitiveMin v E).toNat) =
      orderProduct (fun v => primitiveMin v E) := by
  rw [orderProduct_eq_prod _ (minSupport E) (fun v hv => by simpa using hv)]
  exact Finset.prod_congr rfl (fun v _ => by
    rw [← zpow_natCast, Int.toNat_of_nonneg (primitiveMin_range v E).1])

def archHeight (p : Pair K) : ℝ :=
  ∏ v : InfinitePlace K, max (v p.val.1 ^ 3) (v p.val.2 ^ 2) ^ v.mult

theorem archHeight_pos (p : Pair K) : 0 < archHeight p := by
  apply Finset.prod_pos
  intro v _
  have ha : p.val.1 ≠ 0 ∨ p.val.2 ≠ 0 := by
    by_contra! h
    exact p.property (by simp [h.1,h.2])
  apply pow_pos
  rcases ha with ha|hb
  · exact (pow_pos (InfinitePlace.pos_iff.mpr ha) 3).trans_le (le_max_left _ _)
  · exact (pow_pos (InfinitePlace.pos_iff.mpr hb) 2).trans_le (le_max_right _ _)

theorem finitePlace_pair_max (p : Pair K) (v : FinitePrime K) :
    max (NumberField.FinitePlace.mk v p.val.1 ^ 3)
      (NumberField.FinitePlace.mk v p.val.2 ^ 2) = primeNorm v ^ (-weightedOrder v p) := by
  by_cases ha : p.val.1 = 0
  · have hb : p.val.2 ≠ 0 := fun h => p.property (by simp [ha,h])
    rw [weightedOrder, ite_eq_left ha, ha, map_zero, zero_pow (by decide),
      finitePlace_eq_zpow v hb, max_eq_right (by positivity), ← zpow_natCast,
      ← zpow_mul]
    congr 1
    ring
  · by_cases hb : p.val.2 = 0
    · rw [weightedOrder, ite_eq_right ha, ite_eq_left hb, hb, map_zero, zero_pow (by decide),
        finitePlace_eq_zpow v ha, max_eq_left (pow_nonneg (zpow_nonneg (primeNorm_pos v).le _) _), ← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    · rw [weightedOrder, ite_eq_right ha, ite_eq_right hb, finitePlace_eq_zpow v ha,
        finitePlace_eq_zpow v hb, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      by_cases h : 3 * coeffOrder v p.val.1 ≤ 2 * coeffOrder v p.val.2
      · rw [min_eq_left h, max_eq_left (zpow_le_zpow_right₀ (primeNorm_one_le v) (by omega))]
        congr 1
        ring
      · rw [min_eq_right (by omega), max_eq_right (zpow_le_zpow_right₀ (primeNorm_one_le v) (by omega))]
        congr 1
        ring

private theorem iSup_pair (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 0) (f 1) :=
  eq_of_forall_ge_iff <| by simp [ciSup_le_iff, Fin.forall_fin_two]

theorem ratio_height_eq (p : Pair K) :
    Height.mulHeight₁ (pairRatio p) = archHeight p *
      orderProduct (fun v => -weightedOrder v p) := by
  have hn : ![p.val.1^3,p.val.2^2] ≠ (0 : Fin 2 → K) := by
    intro h
    have ha : p.val.1^3 = 0 := congrFun h 0
    have hb : p.val.2^2 = 0 := congrFun h 1
    exact p.property (by rw [ha,hb]; ring)
  rw [pairRatio, Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hn]
  simp_rw [iSup_pair, Matrix.cons_val_one, Matrix.cons_val_zero,map_pow]
  rw [← finprod_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  change archHeight p * (∏ᶠ v : FinitePrime K, max (NumberField.FinitePlace.mk v p.val.1 ^ 3) (NumberField.FinitePlace.mk v p.val.2 ^ 2)) = archHeight p * orderProduct _
  apply congrArg (archHeight p * ·)
  exact congrArg (fun f : FinitePrime K → ℝ => ∏ᶠ v, f v)
    (funext (finitePlace_pair_max p))

/-- The height comparison for any short pair representing the class, including the axes.
The content contribution is the norm of the fractional ideal to power -12. -/
theorem correctedHeight_eq_orders (p : Pair K) :
    correctedHeight (Quotient.mk (scale K 2) p) = archHeight p *
      orderProduct (fun v => -12 * contentOrder v p) := by
  rw [correctedHeight,minProduct_eq]
  change Height.mulHeight₁ (pairRatio p) * orderProduct (fun v => weightedOrder v p % 12) = _
  rw [ratio_height_eq, mul_assoc, ← orderProduct_add _
    _ ((weightedOrder_cofinite p).mono (fun v h => by simp [h]))
    ((weightedOrder_cofinite p).mono (fun v h => by simp [h]))]
  apply congrArg (archHeight p * ·)
  apply congrArg orderProduct
  funext v
  unfold contentOrder
  omega

abbrev NFFractionalIdeal (K : Type) [Field K] [NumberField K] :=
  FractionalIdeal (𝓞 K)⁰ K

def contentIdeal (p : Pair K) : NFFractionalIdeal K :=
  ∏ᶠ v : FinitePrime K, (v.asIdeal : NFFractionalIdeal K) ^ contentOrder v p

theorem contentIdeal_count (p : Pair K) (v : FinitePrime K) :
    FractionalIdeal.count K v (contentIdeal p) = contentOrder v p :=
  FractionalIdeal.count_finprod K v (contentOrder · p) (contentOrder_cofinite p)

theorem contentIdeal_norm (p : Pair K) :
    (FractionalIdeal.absNorm (contentIdeal p) : ℝ) =
      orderProduct (fun v => contentOrder v p) := by
  let S := (eventually_cofinite.mp (contentOrder_cofinite p)).toFinset
  have hS (v : FinitePrime K) (hv : v ∉ S) : contentOrder v p = 0 := by
    by_contra he
    exact hv ((eventually_cofinite.mp (contentOrder_cofinite p)).mem_toFinset.mpr he)
  rw [contentIdeal, finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
    intro v hv
    by_contra h
    exact hv (by simp [hS v h])), orderProduct_eq_prod _ S hS]
  simp only [map_prod,map_zpow₀,FractionalIdeal.coeIdeal_absNorm,Rat.cast_prod,Rat.cast_zpow,
    Rat.cast_natCast,primeNorm]

theorem correctedHeight_eq_contentIdeal (p : Pair K) :
    correctedHeight (Quotient.mk (scale K 2) p) =
      archHeight p * (FractionalIdeal.absNorm (contentIdeal p) : ℝ)^(-12:ℤ) := by
  rw [correctedHeight_eq_orders,contentIdeal_norm, ← orderProduct_int_mul _ (-12) (contentOrder_cofinite p)]
  apply congrArg (archHeight p * ·)
  apply congrArg orderProduct
  funext v
  ring

end SelmerRank
