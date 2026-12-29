import SelmerRank.MomentLower

set_option autoImplicit false
noncomputable section
open Filter NumberField
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def primeIndicator (S : Finset (FinitePrime K)) (v : FinitePrime K) : ℤ :=
  if v ∈ S then 1 else 0

omit [NumberField K] in
theorem primeIndicator_cofinite (S : Finset (FinitePrime K)) :
    ∀ᶠ v in cofinite, primeIndicator S v = 0 := by
  apply eventually_cofinite.mpr
  apply S.finite_toSet.subset
  intro v hv
  by_contra h
  change v ∉ S at h
  exact hv (by simp [primeIndicator,h])

theorem orderProduct_indicator_one (S : Finset (FinitePrime K)) :
    orderProduct (primeIndicator S) = primeSetNorm S := by
  change orderProduct (fun v => if v ∈ S then (1:ℤ) else 0) = _
  rw [orderProduct_indicator]
  simp [primeSetNorm]

theorem WildExponents.norm_eq_orderProduct (W : WildExponents K) (E : IsoClass K) :
    (W.candidateNorm E : ℝ) = orderProduct (fun v => (W.exponent E v : ℤ)) := by
  rw [orderProduct_eq_prod _ (W.support E) (fun v hv => by simpa using hv),
    W.candidateNorm_prod E _ (Finset.Subset.refl _)]
  simp

/-- Local numerical inequality for the normalized exponents.
The wild primes require only the uniform remainder bound 0 ≤ r < 12. -/
theorem WildExponents.moment_local (W : WildExponents K) (E : IsoClass K)
    (he : regularClass E = true) (v : FinitePrime K) :
    primitiveMin v E + primeIndicator (markedRadicalSupport (markedRatio E)) v +
        primeIndicator (outsideTwistSupport E) v ≤
      primitiveAOrder v E + primitiveBOrder v E + W.exponent E v +
        12 * primeIndicator (wildPlaces K) v := by
  obtain ⟨ha,hb,hprim,hr⟩ := primitiveOrders_regular E he v
  obtain ⟨hr0,hr12⟩ := primitiveMin_range v E
  have hd : ¬ (v ∈ markedRadicalSupport (markedRatio E) ∧ v ∈ outsideTwistSupport E) := by
    simp [outsideTwistSupport,exceptionalSupport]
    tauto
  have hrho : primeIndicator (markedRadicalSupport (markedRatio E)) v +
      primeIndicator (outsideTwistSupport E) v ≤ 1 := by
    by_cases hR : v ∈ markedRadicalSupport (markedRatio E)
    · have hL : v ∉ outsideTwistSupport E := fun h => hd ⟨hR,h⟩
      simp [primeIndicator,hR,hL]
    · by_cases hL : v ∈ outsideTwistSupport E <;> simp [primeIndicator,hR,hL]
  by_cases hv : v ∈ wildPlaces K
  · have hw : primeIndicator (wildPlaces K) v = 1 := by simp [primeIndicator,hv]
    rw [hw]
    omega
  · have ht : (6:𝓞 K) ∉ v.asIdeal := fun h => hv ((mem_wildPlaces v).mpr h)
    have hexp : W.exponent E v = tameFormula v E := by
      rw [WildExponents.exponent,ite_eq_right ht]
    have hw : primeIndicator (wildPlaces K) v = 0 := by simp [primeIndicator,hv]
    rw [hw,hexp]
    by_cases hzero : primitiveMin v E = 0
    · rw [tameFormula,ite_eq_left hzero]
      by_cases hdisc : primitiveDisc v E = 0
      · rw [ite_eq_left hdisc]
        by_cases hab : primitiveAOrder v E + primitiveBOrder v E = 0
        · have ha0 : primitiveAOrder v E = 0 := by omega
          have hb0 : primitiveBOrder v E = 0 := by omega
          have hu := markedRatio_order_tame E he v ht
          have hu' := one_sub_markedRatio_order_tame E he v ht
          rw [ha0,hb0] at hu
          rw [hb0,hdisc] at hu'
          have hR : v ∉ markedRadicalSupport (markedRatio E) := by
            simp [markedRadicalSupport, show coeffOrder v (markedRatio E) = 0 by omega,
              show coeffOrder v (1-markedRatio E) = 0 by omega]
          have hL : v ∉ outsideTwistSupport E := by
            intro hL
            have := mem_twistSupport E v |>.mp (Finset.mem_sdiff.mp hL).1
            omega
          simp [primeIndicator,hR,hL,hzero,ha0,hb0]
        · omega
      · rw [ite_eq_right hdisc]
        omega
    · rw [tameFormula,ite_eq_right hzero]
      omega

theorem WildExponents.moment_product (W : WildExponents K) (E : IsoClass K)
    (he : regularClass E = true) :
    orderProduct (primitiveMin · E) * markedRadical (markedRatio E) *
        primeSetNorm (outsideTwistSupport E) ≤
      primeSetNorm (wildPlaces K)^12 * primitiveCoeffNorm E * W.candidateNorm E := by
  let a := (primitiveMin · E)
  let b := primeIndicator (markedRadicalSupport (markedRatio E))
  let c := primeIndicator (outsideTwistSupport E)
  let d := fun v => primitiveAOrder v E + primitiveBOrder v E
  let f := fun v => (W.exponent E v : ℤ)
  let g := fun v => primeIndicator (wildPlaces K) v * 12
  have ha := primitiveMin_cofinite E
  have hb := primeIndicator_cofinite (markedRadicalSupport (markedRatio E))
  have hc := primeIndicator_cofinite (outsideTwistSupport E)
  have hd : ∀ᶠ v in cofinite, d v = 0 := by
    filter_upwards [primitiveAOrder_cofinite E,primitiveBOrder_cofinite E] with v h₁ h₂
    simp [d,h₁,h₂]
  have hf : ∀ᶠ v in cofinite, f v = 0 := by
    filter_upwards [W.exponent_cofinite E] with v h
    simp [f,h]
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    filter_upwards [primeIndicator_cofinite (wildPlaces K)] with v h
    simp [g,h]
  have hleft : ∀ᶠ v in cofinite, a v + b v = 0 := by
    filter_upwards [ha,hb] with v h₁ h₂
    change a v = 0 at h₁
    change b v = 0 at h₂
    simp [h₁,h₂]
  have hright : ∀ᶠ v in cofinite, d v + f v = 0 := by
    filter_upwards [hd,hf] with v h₁ h₂
    simp [h₁,h₂]
  have hh := orderProduct_mono (fun v => a v+b v+c v) (fun v => d v+f v+g v)
    (by filter_upwards [hleft,hc] with v h₁ h₂; change c v = 0 at h₂; simp [h₁,h₂])
    (by filter_upwards [hright,hg] with v h₁ h₂; simp [h₁,h₂])
    (fun v => by dsimp [a,b,c,d,f,g]; linarith [W.moment_local E he v])
  rw [orderProduct_add _ _ hleft hc,orderProduct_add _ _ ha hb,
    orderProduct_add _ _ hright hg,orderProduct_add _ _ hd hf] at hh
  change _ * orderProduct b * orderProduct c ≤ _ * orderProduct f * orderProduct g at hh
  have hG : orderProduct g = primeSetNorm (wildPlaces K)^12 := by
    unfold g
    rw [orderProduct_int_mul _ _ (primeIndicator_cofinite _), orderProduct_indicator_one]
    norm_num
  rw [hG, ← W.norm_eq_orderProduct E] at hh
  change _ * orderProduct (primeIndicator (markedRadicalSupport (markedRatio E))) *
      orderProduct (primeIndicator (outsideTwistSupport E)) ≤
      primitiveCoeffNorm E * (W.candidateNorm E : ℝ) * primeSetNorm (wildPlaces K)^12 at hh
  rw [orderProduct_indicator_one,orderProduct_indicator_one,mul_comm _ (primeSetNorm (wildPlaces K)^12)] at hh
  exact hh.trans_eq (by ring)

theorem markedRatio_height_le (E : IsoClass K) :
    Height.mulHeight₁ (markedRatio E) ≤
      Height.mulHeight₁ (-4/27 : K) * correctedHeight E := by
  rw [markedRatio]
  refine (Height.mulHeight₁_mul_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Height.mulHeight₁_nonneg _)
  unfold correctedHeight
  exact le_mul_of_one_le_right (Height.mulHeight₁_nonneg _)
    (Finset.one_le_prod₀ fun v _ => one_le_pow₀ (primeNorm_one_le v))

theorem ratio_height_le_marked (E : IsoClass K) :
    Height.mulHeight₁ (classRatio E) ≤
      Height.mulHeight₁ (-27/4 : K) * Height.mulHeight₁ (markedRatio E) := by
  have h : (-27/4:K) * markedRatio E = classRatio E := by
    rw [markedRatio]
    field_simp
  rw [← h]
  exact Height.mulHeight₁_mul_le _ _

/-- The lower moment bound with the same squarefree twist support. All constants
are independent of the curve and of the cutoff. -/
theorem WildExponents.height_ratio_bound (W : WildExponents K) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : IsoClass K, regularClass E = true →
      correctedHeight E ^ (1/6:ℝ) / (W.candidateNorm E : ℝ) ≤
        C * Height.mulHeight₁ (markedRatio E) /
          (markedRadical (markedRatio E) * primeSetNorm (outsideTwistSupport E)) := by
  let C := primeSetNorm (wildPlaces K)^12 * Height.mulHeight₁ (-27/4 : K)
  refine ⟨C,mul_pos (pow_pos (primeSetNorm_pos _) _) (Height.mulHeight₁_pos _),?_⟩
  intro E he
  let H := correctedHeight E
  let U := Height.mulHeight₁ (classRatio E)
  let P := Height.mulHeight₁ (markedRatio E)
  let R := markedRadical (markedRatio E)
  let Q := primeSetNorm (outsideTwistSupport E)
  let N := (W.candidateNorm E : ℝ)
  let G := orderProduct (primitiveMin · E)
  let J := primitiveCoeffNorm E
  let D := primeSetNorm (wildPlaces K)^12
  have hH : 0 < H := zero_lt_one.trans_le (correctedHeight_one_le E)
  have hU : 0 < U := Height.mulHeight₁_pos _
  have hP : 0 < P := Height.mulHeight₁_pos _
  have hR : 0 < R := primeSetNorm_pos _
  have hQ : 0 < Q := primeSetNorm_pos _
  have hN : 0 < N := by dsimp [N]; exact_mod_cast W.candidateNorm_pos E
  have hG : 0 < G := orderProduct_pos _ (primitiveMin_cofinite E)
  have hD : 0 < D := pow_pos (primeSetNorm_pos _) _
  have h₁ : G * R * Q ≤ D * J * N := W.moment_product E he
  have h₂ : J ≤ H ^ (5/6:ℝ) := primitiveCoeffNorm_bound E he
  have h₃ : U ≤ Height.mulHeight₁ (-27/4:K) * P := ratio_height_le_marked E
  have h₄ : H = U * G := by dsimp [H,U,G]; rw [correctedHeight,minProduct_eq]
  have h₅ : H * (R*Q) ≤ C * P * H^(5/6:ℝ) * N := by
    calc
      _ = U * (G*R*Q) := by rw [h₄]; ring
      _ ≤ U * (D*J*N) := mul_le_mul_of_nonneg_left h₁ hU.le
      _ ≤ (Height.mulHeight₁ (-27/4:K)*P)*(D*H^(5/6:ℝ)*N) :=
        mul_le_mul h₃ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hD.le) hN.le)
          (by exact mul_nonneg (mul_nonneg hD.le (primitiveCoeffNorm_pos E).le) hN.le) (by positivity)
      _ = _ := by dsimp [C,D]; ring
  change H^(1/6:ℝ)/N ≤ C*P/(R*Q)
  rw [div_le_div_iff₀ hN (mul_pos hR hQ)]
  have hpow : H = H^(1/6:ℝ)*H^(5/6:ℝ) := by
    rw [← Real.rpow_add hH, show (1/6:ℝ)+5/6=1 by norm_num,Real.rpow_one]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hH (5/6:ℝ))
  calc
    _ = H*(R*Q) := by
      conv_rhs => rw [hpow]
      ac_rfl
    _ ≤ _ := h₅.trans_eq (by ring)

end SelmerRank
