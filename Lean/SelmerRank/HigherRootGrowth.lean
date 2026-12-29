import SelmerRank.HigherRootOrders
import SelmerRank.QuarticRootException

/-! Leading and trailing coefficients bound the orders of any nonzero
rational root. For the archimedean bound use the product formula on
each nonzero integral coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K]

theorem root_growth (w : AbsoluteValue K ℝ) (f : BinaryQuartic K) (x : K)
    (hx : f.eval x 1 = 0) (h : 1 ≤ w x) :
    w f.a₀ * w x ≤ w f.a₁ + w f.a₂ + w f.a₃ + w f.a₄ := by
  have hm : w (f.a₀ * x^4) =
      w (f.a₁*x^3 + f.a₂*x^2 + f.a₃*x + f.a₄) := by
    rw [show f.a₀*x^4 = -(f.a₁*x^3 + f.a₂*x^2 + f.a₃*x + f.a₄) by
      unfold BinaryQuartic.eval at hx; linear_combination hx,w.map_neg]
  have hp : 0 < w x := zero_lt_one.trans_le h
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  rw [mul_assoc,←pow_succ',←map_pow,←map_mul,hm]
  apply (w.add_le _ _).trans
  apply (add_le_add_left (w.add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (w.add_le _ _) _) _).trans
  simp only [map_mul,map_pow,add_mul]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 2 ≤ 3)) (w.nonneg _)))
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide : 3 ≠ 0)) (w.nonneg _)))
    (le_mul_of_one_le_right (w.nonneg _) (one_le_pow₀ h))

theorem root_finite_growth (w : AbsoluteValue K ℝ) (hu : ∀ x y, w (x+y) ≤ max (w x) (w y))
    (f : BinaryQuartic K) (x : K) (hx : f.eval x 1 = 0)
    (h : 1 ≤ w x) (ha : w f.a₁ ≤ 1) (hb : w f.a₂ ≤ 1) (hc : w f.a₃ ≤ 1) (hd : w f.a₄ ≤ 1) :
    w f.a₀ * w x ≤ 1 := by
  have hm : w (f.a₀ * x^4) =
      w (f.a₁*x^3 + f.a₂*x^2 + f.a₃*x + f.a₄) := by
    rw [show f.a₀*x^4 = -(f.a₁*x^3 + f.a₂*x^2 + f.a₃*x + f.a₄) by
      unfold BinaryQuartic.eval at hx; linear_combination hx,w.map_neg]
  have hp : 0 < w x := zero_lt_one.trans_le h
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  rw [mul_assoc,←pow_succ',←map_pow,←map_mul,hm,one_mul]
  apply (hu _ _).trans
  refine max_le ((hu _ _).trans (max_le ((hu _ _).trans (max_le ?_ ?_)) ?_)) (hd.trans (one_le_pow₀ h))
  · rw [map_mul,map_pow]
    exact mul_le_of_le_one_left (by positivity) ha
  · rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left (by positivity) hb).trans (pow_le_pow_right₀ h (by decide))
  · rw [map_mul]
    exact (mul_le_of_le_one_left hp.le hc).trans (le_self_pow₀ h (by decide))

theorem root_reverse (f : BinaryQuartic K) (x : K) (hx : x ≠ 0) (h : f.eval x 1 = 0) :
    f.reverse.eval x⁻¹ 1 = 0 := by
  rw [BinaryQuartic.reverse_eval,show f.eval 1 x⁻¹ = x⁻¹^4 * f.eval x 1 by
    rw [←BinaryQuartic.eval_smul,inv_mul_cancel₀ hx,mul_one],h,mul_zero]


variable [NumberField K]

theorem root_integral_upper (B : ℝ) (a : 𝓞 K)
    (ha : a ∈ integralArchBox B) (v : InfinitePlace K) : v (a:K) ≤ B := by
  change ‖mixedEmbedding K (a:K)‖ ≤ B at ha
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace] at ha
  exact (mixedEmbedding.normAtPlace_apply _ _).symm.trans_le
    ((Finset.le_sup' _ (Finset.mem_univ v)).trans ha)

theorem root_integral_lower (B : ℝ) (hB : 1 ≤ B) (a : 𝓞 K)
    (ha : a ∈ integralArchBox B) (hn : a ≠ 0) (v : InfinitePlace K) :
    1 ≤ v (a:K) * B^Module.finrank ℚ K := by
  by_cases hw : 1 ≤ v (a:K)
  · exact one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ hB)
  have hn' : (a:K) ≠ 0 := by exact_mod_cast hn
  have h₁ : 1 ≤ ∏ u : InfinitePlace K, u (a:K) ^ u.mult := by
    rw [arch_product_eq_orderProduct hn']
    have h := orderProduct_mono (fun _ : FinitePrime K => 0) (fun u => coeffOrder u (a:K))
      (Filter.Eventually.of_forall fun _ => rfl) (coeffOrder_cofinite _) (fun u =>
        globalInteger_coeffOrder_nonneg u a)
    simpa [orderProduct] using h
  have hm : (∏ u : InfinitePlace K, u (a:K) ^ u.mult) ≤ v (a:K) * ∏ u : InfinitePlace K, B ^ u.mult := by
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ v),←Finset.mul_prod_erase _ (fun u => B ^ u.mult) (Finset.mem_univ v),
      ←mul_assoc]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => pow_nonneg (apply_nonneg _ _) _)
      (mul_nonneg (apply_nonneg _ _) (pow_nonneg (zero_le_one.trans hB) _))
    · have hv : 0 < v.mult := InfinitePlace.mult_pos
      exact (pow_le_of_le_one (apply_nonneg _ _) (le_of_not_ge hw) hv.ne').trans
        (le_mul_of_one_le_right (apply_nonneg _ _) (one_le_pow₀ hB))
    · exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (apply_nonneg _ _) _)
        (fun u _ => pow_le_pow_left₀ (apply_nonneg _ _) (root_integral_upper B a ha u) _)
  rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq] at hm
  exact h₁.trans hm

theorem root_arch_bound (B : ℝ) (hB : 1 ≤ B) (f : BinaryQuartic K)
    (a : 𝓞 K) (ha : f.a₀ = (a:K)) (h : a ∈ integralArchBox B) (hn : a ≠ 0)
    (x : K) (hx : f.eval x 1 = 0) (v : InfinitePlace K)
    (h₁ : v f.a₁ ≤ B) (h₂ : v f.a₂ ≤ B) (h₃ : v f.a₃ ≤ B) (h₄ : v f.a₄ ≤ B) :
    v x ≤ 4*B*B^Module.finrank ℚ K := by
  by_cases ht : 1 ≤ v x
  · have he := root_growth v.val f x hx ht
    rw [ha] at he
    change v (a:K) * v x ≤ v f.a₁ + v f.a₂ + v f.a₃ + v f.a₄ at he
    have hp := root_integral_lower B hB a h hn v
    have hg := mul_le_mul_of_nonneg_right (show v (a:K)*v x ≤ 4*B by linarith) (pow_nonneg (zero_le_one.trans hB) (Module.finrank ℚ K))
    exact (le_mul_of_one_le_left (apply_nonneg _ _) hp).trans (by rw [mul_right_comm]; exact hg)
  · exact (le_of_not_ge ht).trans (one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_pow₀ hB))


theorem root_finite_order (f : BinaryQuartic K) (x : K) (hx : x ≠ 0)
    (h : f.eval x 1 = 0) (a : 𝓞 K) (ha : f.a₀ = (a:K)) (hn : a ≠ 0)
    (v : FinitePrime K) (h₁ : FinitePlace.mk v f.a₁ ≤ 1)
    (h₂ : FinitePlace.mk v f.a₂ ≤ 1) (h₃ : FinitePlace.mk v f.a₃ ≤ 1)
    (h₄ : FinitePlace.mk v f.a₄ ≤ 1) :
    -coeffOrder v (a:K) ≤ coeffOrder v x := by
  have hm : 0 ≤ coeffOrder v (a:K) := globalInteger_coeffOrder_nonneg v a
  by_cases ht : 1 ≤ FinitePlace.mk v x
  · have he := root_finite_growth (FinitePlace.mk v).val (FinitePlace.mk v).add_le f x h ht h₁ h₂ h₃ h₄
    rw [ha] at he
    change FinitePlace.mk v (a:K) * FinitePlace.mk v x ≤ 1 at he
    rw [finitePlace_eq_zpow v (show (a:K) ≠ 0 by exact_mod_cast hn),
      finitePlace_eq_zpow v hx,←zpow_add₀ (primeNorm_pos v).ne',←zpow_zero (primeNorm v)] at he
    have hs := (zpow_le_zpow_iff_right₀ (primeNorm_gt_one v)).mp he
    omega
  · rw [finitePlace_eq_zpow v hx,←zpow_zero (primeNorm v)] at ht
    have hs := (zpow_le_zpow_iff_right₀ (primeNorm_gt_one v)).not.mp ht
    omega


def integerQuartic (a : Fin 5 → 𝓞 K) : BinaryQuartic K :=
  BinaryQuartic.ofCoeffs (fun i => (a i : K))

theorem root_bounds (B : ℝ) (hB : 1 ≤ B) (a : Fin 5 → 𝓞 K)
    (ha : ∀ i, a i ∈ integralArchBox B) (h₀ : a 0 ≠ 0) (h₄ : a 4 ≠ 0)
    (x : K) (hx : x ≠ 0) (h : (integerQuartic a).eval x 1 = 0) :
    (∀ v : FinitePrime K, -coeffOrder v (a 0:K) ≤ coeffOrder v x ∧
      coeffOrder v x ≤ coeffOrder v (a 4:K)) ∧
    ∀ v : InfinitePlace K, v x ≤ 4*B*B^Module.finrank ℚ K ∧
      v x⁻¹ ≤ 4*B*B^Module.finrank ℚ K := by
  have hr := root_reverse _ x hx h
  constructor
  · intro v
    have ht (i : Fin 5) : FinitePlace.mk v (a i:K) ≤ 1 := by
      by_cases hz : (a i:K) = 0
      · rw [hz,map_zero]
        exact zero_le_one
      rw [finitePlace_eq_zpow _ hz]
      exact zpow_le_one_of_nonpos₀ (primeNorm_one_le v)
        (neg_nonpos.mpr (globalInteger_coeffOrder_nonneg _ _))
    refine ⟨root_finite_order _ x hx h _ rfl h₀ v (ht 1) (ht 2) (ht 3) (ht 4),?_⟩
    have hs := root_finite_order _ x⁻¹ (inv_ne_zero hx) hr _ rfl h₄ v (ht 3) (ht 2) (ht 1) (ht 0)
    rwa [coeffOrder_inv,neg_le_neg_iff] at hs
  · intro v
    have ht (i : Fin 5) := root_integral_upper B (a i) (ha i) v
    exact ⟨root_arch_bound B hB _ _ rfl (ha 0) h₀ _ h v (ht 1) (ht 2) (ht 3) (ht 4),
      root_arch_bound B hB _ _ rfl (ha 4) h₄ _ hr v (ht 3) (ht 2) (ht 1) (ht 0)⟩

end SelmerRank.HigherRecord

