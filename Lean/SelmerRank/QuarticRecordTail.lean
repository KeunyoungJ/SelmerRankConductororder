import SelmerRank.QuarticBadRecord
import SelmerRank.OrbitAveraging

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The cost of the signed record expansion is subpower in the
actual scaled discriminant norm. This uses all primes of that
discriminant, including those of valuation one. -/
theorem quarticRecordSieve_abs_bound (ε : ℝ) (he : 0<ε) :
    ∃ M : ℝ,0<M ∧ ∀ (x : Fin 5→𝓞 K) (A B : K)
      (_hf : integralQuartic x∈quarticInvariantFiber A B) (Z : ℝ),
      orderProduct (fun v=>coeffOrder v (scaledQuarticDisc A B))≤Z →
      ∀ (w : FinitePrime K→ℝ) (Ψ : Finset (FinitePrime K)→ℝ),
      (∀ v∈scaledQuarticSupport A B,|w v|≤1) →
      (∀ I⊆scaledQuarticSupport A B,|Ψ I|≤1) →
      (∑ I∈(scaledQuarticSupport A B).powerset,
        ∑ J∈((scaledQuarticSupport A B)\I).powerset,
          |(-1:ℝ)^J.card*((∏ v∈I,w v)*Ψ I)|)≤M*Z^ε := by
  obtain ⟨M,hM,h⟩ := three_pow_primeSet_small_exponent (K:=K) ε he
  refine ⟨M,hM,?_⟩
  intro x A B hf Z hZ w Ψ hw hΨ
  exact (recordSieve_absolute _ w hw Ψ hΨ).trans ((h _).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (primeSetNorm_pos _).le ((quartic_support_norm_le x hf).trans hZ) he.le) hM.le))

/-- A uniform subpower cost can be absorbed into an averaged
point-count saving. The finite constant permits nonnegative
integration without an additional measurability obligation. -/
theorem weightedTail_lintegral_bound_null {G X : Type} [MeasurableSpace G]
    (μ : Measure G) (F : Set G) (S : G→Finset X) (w : G→X→ℝ≥0∞)
    (Z M C η ε : ℝ) (hZ : 0<Z) (_hM : 0≤M) (hC : 0≤C)
    (V : ℝ≥0∞)
    (hcount : ∫⁻ g in F,((S g).card:ℝ≥0∞) ∂μ≤ENNReal.ofReal (M*Z^(5/6-η))*V)
    (hw : ∀ g∈F,∀ x∈S g,w g x≤ENNReal.ofReal (C*Z^ε))
    (hF : NullMeasurableSet F μ) :
    ∫⁻ g in F, ∑ x∈S g,w g x ∂μ≤
      ENNReal.ofReal (C*M*Z^(5/6-η+ε))*V := by
  have hh : ∀ g∈F,(∑ x∈S g,w g x)≤ENNReal.ofReal (C*Z^ε)*((S g).card:ℝ≥0∞) := by
    intro g hg
    calc
      _ ≤ ∑ x∈S g,ENNReal.ofReal (C*Z^ε) := Finset.sum_le_sum fun x hx=>hw g hg x hx
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  calc
    _ ≤ ∫⁻ g in F,ENNReal.ofReal (C*Z^ε)*((S g).card:ℝ≥0∞) ∂μ :=
      lintegral_mono_ae (by filter_upwards [ae_restrict_mem₀ hF] with g hg using hh g hg)
    _ = ENNReal.ofReal (C*Z^ε)*(∫⁻ g in F,((S g).card:ℝ≥0∞) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hcount (by positivity)).trans_eq ?_
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤C*Z^ε)]
      have he : (C*Z^ε)*(M*Z^(5/6-η))=C*M*Z^(5/6-η+ε) := by
        rw [Real.rpow_add hZ]
        ring
      rw [he]


theorem weightedTail_lintegral_bound {G X : Type} [MeasurableSpace G]
    (μ : Measure G) (F : Set G) (S : G→Finset X) (w : G→X→ℝ≥0∞)
    (Z M C η ε : ℝ) (hZ : 0<Z) (_hM : 0≤M) (hC : 0≤C)
    (V : ℝ≥0∞)
    (hcount : ∫⁻ g in F,((S g).card:ℝ≥0∞) ∂μ≤ENNReal.ofReal (M*Z^(5/6-η))*V)
    (hw : ∀ g∈F,∀ x∈S g,w g x≤ENNReal.ofReal (C*Z^ε))
    (hF : MeasurableSet F) :
    ∫⁻ g in F, ∑ x∈S g,w g x ∂μ≤
      ENNReal.ofReal (C*M*Z^(5/6-η+ε))*V :=
  weightedTail_lintegral_bound_null μ F S w Z M C η ε hZ _hM hC V hcount hw hF.nullMeasurableSet


/-- The averaged absolute record expansion for the actual integral
quartic points inherits any smaller positive power saving. -/
theorem quarticRecordTail_lintegral_bound {G : Type} [MeasurableSpace G]
    (μ : Measure G) (F : Set G) (hF : MeasurableSet F)
    (ε : ℝ) (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (S : G→Finset (Fin 5→𝓞 K))
      (A B : (Fin 5→𝓞 K)→K)
      (w : G→(Fin 5→𝓞 K)→FinitePrime K→ℝ)
      (Ψ : G→(Fin 5→𝓞 K)→Finset (FinitePrime K)→ℝ)
      (Z M η : ℝ) (V : ℝ≥0∞),0<Z→0≤M→
      (∀ g∈F,∀ x∈S g,integralQuartic x∈quarticInvariantFiber (A x) (B x) ∧
        orderProduct (fun v=>coeffOrder v (scaledQuarticDisc (A x) (B x)))≤Z) →
      (∀ g∈F,∀ x∈S g,∀ v∈scaledQuarticSupport (A x) (B x),|w g x v|≤1) →
      (∀ g∈F,∀ x∈S g,∀ I⊆scaledQuarticSupport (A x) (B x),|Ψ g x I|≤1) →
      (∫⁻ g in F,((S g).card:ℝ≥0∞) ∂μ≤ENNReal.ofReal (M*Z^(5/6-η))*V) →
      ∫⁻ g in F,∑ x∈S g,ENNReal.ofReal
        (∑ I∈(scaledQuarticSupport (A x) (B x)).powerset,
          ∑ J∈((scaledQuarticSupport (A x) (B x))\I).powerset,
            |(-1:ℝ)^J.card*((∏ v∈I,w g x v)*Ψ g x I)|) ∂μ≤
        ENNReal.ofReal (C*M*Z^(5/6-η+ε))*V := by
  obtain ⟨C,hC,h⟩ := quarticRecordSieve_abs_bound (K:=K) ε he
  refine ⟨C,hC,?_⟩
  intro S A B w Ψ Z M η V hZ hM hpair hw hΨ hcount
  refine weightedTail_lintegral_bound μ F S _ Z M C η ε hZ hM hC.le V hcount ?_ hF
  intro g hg x hx
  exact ENNReal.ofReal_le_ofReal (h x (A x) (B x) (hpair g hg x hx).1 Z
    (hpair g hg x hx).2 (w g x) (Ψ g x) (hw g hg x hx) (hΨ g hg x hx))

end SelmerRank
