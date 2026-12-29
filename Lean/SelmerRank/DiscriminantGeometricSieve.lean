import SelmerRank.DiscriminantLargePrimeSieve

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

/-- Large-prime geometric sieve for the actual singular discriminant
locus, with a power-sized cutoff. This estimate is sufficient for R3:
for coefficient bound B and degree r=[K:Q], it is
O(B^(r*d)/M+B^(r*(d-1))) with d=n+1. -/
theorem largePrimeSingularBox_power_bound (hn : 0<n) (he : 0<e) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ B M : ℝ, 2≤B → B^δ≤M →
      ((D.largePrimeSingularBox (K:=K) B M).ncard:ℝ)≤
        C*(B^(Module.finrank ℚ K*(n+1))/M+B^(Module.finrank ℚ K*n)) := by
  let r := Module.finrank ℚ K
  let a := D.shearSize (K:=K)
  let d := D.resultantPolynomial.totalDegree
  let U := integralPolynomialArchConstant (K:=K) D.resultantPolynomial
  let c₀ : ℝ := 1+3^r
  let c₁ : ℝ := c₀*a^r
  let L : ℝ := (r:ℝ)*(Real.log U+d*Real.log a)
  let c₂ : ℝ := (L/Real.log 2+(r:ℝ)*d)/δ
  let c₃ : ℝ := (d:ℝ)*c₁^(n-1)*c₀
  let c₄ : ℝ := c₁^n*c₂*(e:ℝ)*3^r
  have ha : 1≤a := D.shearSize_one_le
  have hU : 1≤U := integralPolynomialArchConstant_one_le _
  have ha0 : 0<a := zero_lt_one.trans_le ha
  have hU0 : 0<U := zero_lt_one.trans_le hU
  have hL : 0≤L := by
    dsimp [L]
    exact mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hU) (mul_nonneg (by positivity) (Real.log_nonneg ha)))
  have hc₂ : 0≤c₂ := by
    dsimp [c₂]
    exact div_nonneg (add_nonneg (div_nonneg hL (Real.log_pos (by norm_num)).le) (by positivity)) hδ.le
  have hc₃ : 0≤c₃ := by dsimp [c₃,c₁,c₀]; positivity
  have hc₄ : 0≤c₄ := by dsimp [c₄,c₁,c₀]; positivity
  refine ⟨1+c₃+c₄,by linarith,?_⟩
  intro B M hB hM
  have hB1 : 1≤B := by linarith
  have hB0 : 0<B := by linarith
  have hM1 : 1<M := (Real.one_lt_rpow (by linarith) hδ).trans_le hM
  let b := B^r
  have hb : 1≤b := one_le_pow₀ hB1
  have hX : 1≤a*B := one_le_mul_of_one_le_of_one_le ha hB1
  let S := integralArchBoxFinset (K:=K) B hB0.le
  let T := integralArchBoxFinset (K:=K) (a*B) (zero_lt_one.trans_le hX).le
  have hS : (S.card:ℝ)≤c₀*b := by
    refine (integralArchBoxFinset_card B hB0.le).trans ?_
    dsimp [c₀,b]
    rw [mul_pow,add_mul,one_mul]
    linarith
  have hT : (T.card:ℝ)≤c₁*b := by
    refine (integralArchBoxFinset_card (a*B) (zero_lt_one.trans_le hX).le).trans ?_
    dsimp [c₁,c₀,b]
    rw [mul_pow,mul_pow,add_mul,one_mul]
    have hh : 1≤a^r*B^r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hb
    linarith
  have hlog : Real.log ((U*(a*B)^d)^r)/Real.log M≤c₂ := by
    have hBln := Real.log_le_log (by norm_num : (0:ℝ)<2) hB
    have hMln := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hM
    rw [Real.log_rpow hB0] at hMln
    have hMln0 := Real.log_pos hM1
    have h2ln : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hLB : L≤L/Real.log 2*Real.log B := by
      have hh := mul_le_mul_of_nonneg_left hBln (div_nonneg hL h2ln.le)
      rwa [div_mul_cancel₀ _ h2ln.ne'] at hh
    apply (div_le_iff₀ hMln0).mpr
    rw [Real.log_pow,Real.log_mul hU0.ne' (pow_ne_zero _ (mul_ne_zero ha0.ne' hB0.ne')),
      Real.log_pow,Real.log_mul ha0.ne' hB0.ne']
    have hc : c₂*δ=L/Real.log 2+(r:ℝ)*d := by dsimp [c₂]; field_simp
    calc
      _ = L+(r:ℝ)*d*Real.log B := by dsimp [L]; ring
      _ ≤ (L/Real.log 2+(r:ℝ)*d)*Real.log B := by linarith [hLB]
      _ = c₂*(δ*Real.log B) := by rw [← hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMln hc₂
  have h := D.largePrimeSingularBox_explicit (K:=K) hn he B M hB1 hM1
  change _≤(d:ℝ)*(T.card:ℝ)^(n-1)*S.card+
      (T.card:ℝ)^n*(Real.log ((U*(a*B)^d)^r)/Real.log M)*((e:ℝ)*3^r*(b/M+1)) at h
  have hlog0 : 0≤Real.log ((U*(a*B)^d)^r)/Real.log M :=
    div_nonneg (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hX)))) (Real.log_pos hM1).le
  have hc : 0≤(e:ℝ)*3^r*(b/M+1) := by positivity
  have hleft : (d:ℝ)*(T.card:ℝ)^(n-1)*S.card≤c₃*b^n := by
    calc
      _ ≤ (d:ℝ)*(c₁*b)^(n-1)*(c₀*b) := by
        gcongr
      _ = _ := by
        dsimp [c₃]
        rw [mul_pow,← show b^(n-1)*b=b^n by rw [← pow_succ,show n-1+1=n by omega]]
        ring
  have hright : (T.card:ℝ)^n*(Real.log ((U*(a*B)^d)^r)/Real.log M)*((e:ℝ)*3^r*(b/M+1))≤
      c₄*b^n*(b/M+1) := by
    calc
      _ ≤ (c₁*b)^n*c₂*((e:ℝ)*3^r*(b/M+1)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hT _)
          hlog hlog0 (by dsimp [c₁,c₀]; positivity)) hc
      _ = _ := by dsimp [c₄]; rw [mul_pow]; ring
  refine h.trans ((add_le_add hleft hright).trans ?_)
  have hbn : b^n=B^(r*n) := by dsimp [b]; rw [pow_mul]
  have hbn₁ : b^(n+1)=B^(r*(n+1)) := by dsimp [b]; rw [pow_mul]
  rw [← hbn,← hbn₁,pow_succ]
  have hM0 : 0<M := zero_lt_one.trans hM1
  have hb₀ : 0≤b^n := pow_nonneg (zero_le_one.trans hb) _
  have hb₁ : 0≤b/M := by positivity
  have hs : 0≤b^n*b/M := by positivity
  calc
    _ = c₃*b^n+c₄*(b^n*b/M+b^n) := by ring
    _ ≤ c₃*(b^n*b/M+b^n)+c₄*(b^n*b/M+b^n) := by
      gcongr
      linarith
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hs hb₀)

end SelmerRank.HomogeneousDiscriminant
