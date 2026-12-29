import SelmerRank.DiscriminantHeight
import SelmerRank.LocalDensitySeries
import SelmerRank.InvariantPairBadIdeal
import SelmerRank.TwistArithmetic
import SelmerRank.IntegralBoxPacking

/-! Counting the possible finite orders of a rational root. Large prime
norms absorb the divisor factors, leaving a constant from a fixed set. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem divisor_factor (s : ℝ) (hs : 0 < s) (q : ℝ) (hq : 2 ≤ q) (m : ℕ) :
    (m:ℝ) + 1 ≤ (1 + 1/(s*Real.log 2)) * (q^m)^s := by
  have hp : 0 < s * Real.log 2 := mul_pos hs (Real.log_pos (by norm_num))
  have hq' : 0 < q := by linarith
  have ht : (m:ℝ) * (s*Real.log 2) + 1 ≤ (q^m)^s := by
    rw [Real.rpow_def_of_pos (pow_pos hq' _),Real.log_pow]
    refine le_trans (add_le_add_left (show (m:ℝ)*(s*Real.log 2) ≤ (m:ℝ)*Real.log q*s by
      rw [mul_comm s (Real.log 2), mul_assoc (m:ℝ) (Real.log q) s]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.log_le_log (by norm_num) hq) hs.le)
        (Nat.cast_nonneg _)) _) (Real.add_one_le_exp _)
  have hm : (m:ℝ) ≤ 1/(s*Real.log 2) * (q^m)^s := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hp]
    exact le_trans (le_add_of_nonneg_right zero_le_one) ht
  rw [add_mul,one_mul,add_comm]
  exact add_le_add (le_trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp.le)) ht) hm

theorem divisor_factor_large (s : ℝ) (q : ℝ) (hq : 0 ≤ q) (h : 2 ≤ q^s) (m : ℕ) :
    (m:ℝ) + 1 ≤ (q^m)^s := by
  rw [←Real.rpow_natCast_mul hq, mul_comm, Real.rpow_mul_natCast hq]
  exact (by exact_mod_cast m.lt_two_pow_self : (m:ℝ)+1 ≤ 2^m).trans
    (pow_le_pow_left₀ (by norm_num) h _)

theorem divisor_product (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (FinitePrime K)) (m : FinitePrime K → ℕ),
      (∏ v ∈ S, ((m v:ℝ) + 1)) ≤ C * (∏ v ∈ S, primeNorm v ^ m v)^s := by
  let T := (smallPrimes_finite K ⌈(2:ℝ)^(1/s)⌉₊).toFinset
  let R := 1 + 1/(s*Real.log 2)
  have hR : 1 ≤ R := by
    unfold R
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨R^T.card,pow_pos (zero_lt_one.trans_le hR) _,fun S m => ?_⟩
  rw [real_rpow_prod _ _ (fun v _ => pow_nonneg (primeNorm_pos v).le _) s]
  have h (v : FinitePrime K) (hv : v ∈ S) :
      (m v:ℝ) + 1 ≤ (if v ∈ T then R else 1) * (primeNorm v ^ m v)^s := by
    by_cases ht : v ∈ T
    · rw [ite_eq_left ht]
      exact divisor_factor s hs _ (primeNorm_two_le v) _
    · rw [ite_eq_right ht,one_mul]
      apply divisor_factor_large s _ (primeNorm_pos v).le
      have hq : 2^(1/s) ≤ primeNorm v := by
        have hw : ¬v ∈ smallPrimes K ⌈(2:ℝ)^(1/s)⌉₊ := fun h =>
          ht ((smallPrimes_finite _ _).mem_toFinset.mpr h)
        exact (Nat.le_ceil _).trans (by unfold primeNorm; exact_mod_cast (le_of_not_ge (fun h => hw (Or.inr h))))
      have hk := Real.rpow_le_rpow (by positivity) hq hs.le
      rwa [←Real.rpow_mul (by norm_num),one_div,inv_mul_cancel₀ hs.ne',Real.rpow_one] at hk
  apply (Finset.prod_le_prod₀ (fun v _ => by positivity) h).trans
  rw [Finset.prod_mul_distrib,←Finset.prod_filter,Finset.prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Finset.card_le_card
    (fun _ hv => (Finset.mem_filter.mp hv).2)))
    (Finset.prod_nonneg fun v _ => Real.rpow_nonneg (pow_nonneg (primeNorm_pos v).le _) _)


def rootSupport (a b : 𝓞 K) : Finset (FinitePrime K) :=
  coeffSupport (a:K) ∪ coeffSupport (b:K)

def RootOrderLabel (a b : 𝓞 K) :=
  ∀ v : rootSupport a b, ↥(Finset.Icc (-coeffOrder v.val (a:K)) (coeffOrder v.val (b:K)))

instance rootOrderLabelFintype (a b : 𝓞 K) : Fintype (RootOrderLabel a b) := by
  unfold RootOrderLabel
  infer_instance

theorem root_order_card (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ a b : 𝓞 K, a ≠ 0 → b ≠ 0 →
      a ∈ integralArchBox B → b ∈ integralArchBox B →
      (Fintype.card (RootOrderLabel a b) : ℝ) ≤ C * (B^Module.finrank ℚ K)^(2*s) := by
  obtain ⟨C,hC,hw⟩ := divisor_product (K:=K) s hs
  refine ⟨C,hC,fun B hB a b ha hb ha' hb' => ?_⟩
  let S := rootSupport a b
  let f := fun v : FinitePrime K => coeffOrder v (a:K) + coeffOrder v (b:K)
  have hf (v : FinitePrime K) : 0 ≤ f v :=
    add_nonneg (globalInteger_coeffOrder_nonneg _ _) (globalInteger_coeffOrder_nonneg _ _)
  have h₁ : (Fintype.card (RootOrderLabel a b) : ℝ) =
      ∏ v ∈ S, ((f v).toNat + 1 : ℝ) := by
    unfold RootOrderLabel
    rw [Fintype.card_pi,Nat.cast_prod,←Finset.prod_attach S]
    apply Finset.prod_congr rfl
    intro v _
    rw [Fintype.card_coe,Int.card_Icc]
    have hv : coeffOrder v.val (b:K) + 1 - -coeffOrder v.val (a:K) = f v.val + 1 := by unfold f; ring
    rw [hv,Int.toNat_add (hf _) (by decide),Nat.cast_add]
    norm_num
  have h₂ : (∏ v ∈ S, primeNorm v ^ (f v).toNat) = orderProduct f := by
    rw [orderProduct_eq_prod _ S (by
      intro v hv
      simp only [S,rootSupport,Finset.mem_union,mem_coeffSupport,not_or,not_ne_iff] at hv
      simp [f,hv.1,hv.2])]
    apply Finset.prod_congr rfl
    intro v _
    rw [←zpow_natCast,Int.toNat_of_nonneg (hf v)]
  have hk (a : 𝓞 K) (ha : a ≠ 0) (h : a ∈ integralArchBox B) :
      orderProduct (fun v => coeffOrder v (a:K)) ≤ B^Module.finrank ℚ K := by
    have hne : (a:K) ≠ 0 := by exact_mod_cast ha
    rw [←arch_product_eq_orderProduct hne,←InfinitePlace.sum_mult_eq,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀
    · exact fun _ _ => pow_nonneg (apply_nonneg _ _) _
    intro v _
    apply pow_le_pow_left₀ (apply_nonneg _ _)
    change ‖mixedEmbedding K (a:K)‖ ≤ B at h
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace] at h
    exact (mixedEmbedding.normAtPlace_apply _ _).symm.trans_le
      ((Finset.le_sup' _ (Finset.mem_univ v)).trans h)
  rw [h₁]
  apply (hw S fun v => (f v).toNat).trans
  rw [h₂,show orderProduct f = _ from orderProduct_add _ _ (coeffOrder_cofinite (a:K))
    (coeffOrder_cofinite (b:K)),Real.rpow_mul (by positivity),Real.rpow_two,sq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg (orderProduct_pos _ (coeffOrder_cofinite (a:K))).le
      (orderProduct_pos _ (coeffOrder_cofinite (b:K))).le)
    (mul_le_mul (hk a ha ha') (hk b hb hb') (orderProduct_pos _ (coeffOrder_cofinite _)).le
      (by positivity)) hs.le) hC.le

end SelmerRank.HigherRecord

