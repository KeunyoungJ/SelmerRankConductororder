import SelmerRank.IntegralBoxPacking
import SelmerRank.HomogeneousDiscriminantSeries

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField NumberField.mixedEmbedding
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem integralPrimeSupport_finite (a : 𝓞 K) (ha : a≠0) :
    {v : FinitePrime K | a∈v.asIdeal}.Finite := by
  have h : Ideal.span {a}≠⊥ := Ideal.span_singleton_eq_bot.not.mpr ha
  exact (Ideal.finite_factors h).subset fun v hv=>Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)

def integralPrimeSupport (a : 𝓞 K) (ha : a≠0) : Finset (FinitePrime K) :=
  (integralPrimeSupport_finite a ha).toFinset

theorem integralPrimeSupport_mem (a : 𝓞 K) (ha : a≠0) (v : FinitePrime K) :
    v∈integralPrimeSupport a ha ↔ a∈v.asIdeal := Set.Finite.mem_toFinset _

theorem primeSetNorm_le_norm_of_mem (a : 𝓞 K) (ha : a≠0)
    (S : Finset (FinitePrime K)) (hs : ∀ v∈S,a∈v.asIdeal) :
    primeSetNorm S≤mixedEmbedding.norm (integerArchEmbedding K a) := by
  have hcop : Set.Pairwise (S:Set (FinitePrime K)) (fun v w=>IsCoprime v.asIdeal w.asIdeal) := by
    intro v hv w hw hne
    exact Ideal.isCoprime_of_isMaximal (fun h=>hne (IsDedekindDomain.HeightOneSpectrum.ext h))
  have hd : (∏ v∈S,v.asIdeal)∣Ideal.span {a} := by
    apply Finset.prod_dvd_of_coprime hcop
    intro v hv
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hs v hv))
  have hn : (∏ v∈S,v.asIdeal.absNorm)∣(Ideal.span {a}).absNorm := by
    simpa only [map_prod] using map_dvd Ideal.absNorm hd
  have hn₀ : 0<(Ideal.span {a}).absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr ha))
  have h := Nat.le_of_dvd hn₀ hn
  have hcast : ((∏ v∈S,v.asIdeal.absNorm:ℕ):ℝ)=primeSetNorm S := by simp [primeSetNorm,primeNorm,Nat.cast_prod]
  rw [← hcast]
  change ((∏ v∈S,v.asIdeal.absNorm:ℕ):ℝ)≤mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K a))
  rw [mixedEmbedding.norm_eq_norm,← Algebra.coe_norm_int,Rat.cast_abs,Rat.cast_intCast,← Int.cast_abs,
    ← Nat.cast_natAbs,← Ideal.absNorm_span_singleton]
  exact_mod_cast h

theorem primeSetNorm_card_log_bound (S : Finset (FinitePrime K)) (M U : ℝ)
    (hM : 1<M) (hs : ∀ v∈S,M≤primeNorm v) (hU : primeSetNorm S≤U) :
    (S.card:ℝ)≤Real.log U/Real.log M := by
  have hprod : M^S.card≤primeSetNorm S := by
    rw [← Finset.prod_const (s:=S)]
    exact Finset.prod_le_prod₀ (fun _ _=>hM.le.trans' zero_le_one) hs
  have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans hM) _) (hprod.trans hU)
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hM)).mpr hlog

/-- A fixed coefficient norm for an actual polynomial. -/
def integralPolynomialArchConstant {d : ℕ} (P : MvPolynomial (Fin d) ℤ) : ℝ :=
  1+∑ m∈P.support,‖integerArchEmbedding K (P.coeff m:𝓞 K)‖

theorem integralPolynomialArchConstant_one_le {d : ℕ} (P : MvPolynomial (Fin d) ℤ) :
    1 ≤ integralPolynomialArchConstant (K:=K) P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>norm_nonneg _)

theorem integralPolynomialArch_bound {d : ℕ} (P : MvPolynomial (Fin d) ℤ) (B : ℝ) (hB : 1≤B)
    (x : Fin d→𝓞 K) (hx : ∀ i,x i∈integralArchBox B) :
    ‖integerArchEmbedding K (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) x P)‖≤
      integralPolynomialArchConstant (K:=K) P*B^P.totalDegree := by
  rw [MvPolynomial.hom_eval₂,MvPolynomial.eval₂_eq]
  calc
    _ ≤ ∑ m∈P.support,‖((integerArchEmbedding K).comp (Int.castRingHom (𝓞 K))) (P.coeff m)*
        m.prod (fun i k=>integerArchEmbedding K (x i)^k)‖ := norm_sum_le _ _
    _ ≤ ∑ m∈P.support,‖integerArchEmbedding K (P.coeff m:𝓞 K)‖*B^P.totalDegree := by
      apply Finset.sum_le_sum
      intro m hm
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Finsupp.prod]
      calc
        _ ≤ ∏ i∈m.support,‖integerArchEmbedding K (x i)^m i‖ := Finset.norm_prod_le _ _
        _ ≤ ∏ i∈m.support,B^m i := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
          (fun i _=>(norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hx i) _))
        _ = B^m.degree := by rw [Finset.prod_pow_eq_pow_sum]; rfl
        _ ≤ _ := pow_le_pow_right₀ hB (MvPolynomial.le_totalDegree hm)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hB) _)
      unfold integralPolynomialArchConstant
      linarith

theorem integralPolynomialNorm_bound {d : ℕ} (P : MvPolynomial (Fin d) ℤ) (B : ℝ) (hB : 1≤B)
    (x : Fin d→𝓞 K) (hx : ∀ i,x i∈integralArchBox B) :
    mixedEmbedding.norm (integerArchEmbedding K (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) x P))≤
      (integralPolynomialArchConstant (K:=K) P*B^P.totalDegree)^(Module.finrank ℚ K) :=
  (archNorm_le_sup_pow _).trans (pow_le_pow_left₀ (norm_nonneg _) (integralPolynomialArch_bound P B hB x hx) _)

end SelmerRank
