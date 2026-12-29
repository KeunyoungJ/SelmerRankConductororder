import SelmerRank.MarkedRadical

set_option autoImplicit false
noncomputable section
open Filter NumberField IsDedekindDomain
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def primitiveAOrder (v : FinitePrime K) (E : IsoClass K) : ℤ :=
  coeffOrder v E.out.val.1 - 4 * contentOrder v E.out

def primitiveBOrder (v : FinitePrime K) (E : IsoClass K) : ℤ :=
  coeffOrder v E.out.val.2 - 6 * contentOrder v E.out

theorem primitiveAOrder_cofinite (E : IsoClass K) :
    ∀ᶠ v in cofinite, primitiveAOrder v E = 0 := by
  filter_upwards [coeffOrder_cofinite E.out.val.1, contentOrder_cofinite E.out] with v ha hb
  simp [primitiveAOrder,ha,hb]

theorem primitiveBOrder_cofinite (E : IsoClass K) :
    ∀ᶠ v in cofinite, primitiveBOrder v E = 0 := by
  filter_upwards [coeffOrder_cofinite E.out.val.2, contentOrder_cofinite E.out] with v ha hb
  simp [primitiveBOrder,ha,hb]

theorem primitiveOrders_regular (E : IsoClass K) (he : regularClass E = true)
    (v : FinitePrime K) :
    0 ≤ primitiveAOrder v E ∧ 0 ≤ primitiveBOrder v E ∧
      (primitiveAOrder v E < 4 ∨ primitiveBOrder v E < 6) ∧
      primitiveMin v E = min (3*primitiveAOrder v E) (2*primitiveBOrder v E) := by
  obtain ⟨ha,hb⟩ := (regularClass_out E).mp he
  have h := contentOrder_regular v E.out ha hb
  have hr : primitiveMin v E = weightedOrder v E.out % 12 := by
    conv_lhs => rw [← Quotient.out_eq E]
    rfl
  rw [hr,weightedOrder,ite_eq_right ha,ite_eq_right hb]
  unfold primitiveAOrder primitiveBOrder
  rw [h]
  omega

omit [NumberField K] in
theorem classRatio_out (E : IsoClass K) : classRatio E = pairRatio E.out := by
  conv_lhs => rw [← Quotient.out_eq E]
  rfl

omit [NumberField K] in
theorem classRatio_ne_zero (E : IsoClass K) (he : regularClass E = true) :
    classRatio E ≠ 0 := by
  rw [classRatio_out, pairRatio]
  obtain ⟨ha,hb⟩ := (regularClass_out E).mp he
  exact div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)

theorem ratio_order_eq (E : IsoClass K) (he : regularClass E = true) (v : FinitePrime K) :
    coeffOrder v (classRatio E) = 3*primitiveAOrder v E - 2*primitiveBOrder v E := by
  obtain ⟨ha,hb⟩ := (regularClass_out E).mp he
  rw [classRatio_out,pairRatio,coeffOrder_div v (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    coeffOrder_pow v ha, coeffOrder_pow v hb,primitiveAOrder,primitiveBOrder]
  push_cast
  ring

theorem primitive_sum_order (E : IsoClass K) (he : regularClass E = true) (v : FinitePrime K) :
    6*(primitiveAOrder v E + primitiveBOrder v E) =
      5*primitiveMin v E + 2*max (coeffOrder v (classRatio E)) 0 +
        3*max (-coeffOrder v (classRatio E)) 0 := by
  rw [ratio_order_eq E he, (primitiveOrders_regular E he v).2.2.2]
  omega

def primitiveCoeffNorm (E : IsoClass K) : ℝ :=
  orderProduct (fun v => primitiveAOrder v E + primitiveBOrder v E)

theorem primitiveCoeffNorm_pos (E : IsoClass K) : 0 < primitiveCoeffNorm E :=
  orderProduct_pos _ (by
    filter_upwards [primitiveAOrder_cofinite E,primitiveBOrder_cofinite E] with v ha hb
    simp [ha,hb])

/-- The normalized nonzero coefficients satisfy Nm(A B) ≤ H₀^(5/6). -/
theorem primitiveCoeffNorm_bound (E : IsoClass K) (he : regularClass E = true) :
    primitiveCoeffNorm E ≤ correctedHeight E ^ (5/6:ℝ) := by
  let a := fun v => primitiveAOrder v E + primitiveBOrder v E
  let b := fun v => primitiveMin v E * 5
  let c := fun v => max (coeffOrder v (classRatio E)) 0 * 2
  let d := fun v => max (-coeffOrder v (classRatio E)) 0 * 3
  have ha : ∀ᶠ v in cofinite, a v = 0 := by
    filter_upwards [primitiveAOrder_cofinite E,primitiveBOrder_cofinite E] with v ha hb
    simp [a,ha,hb]
  have hb : ∀ᶠ v in cofinite, b v = 0 := by
    filter_upwards [primitiveMin_cofinite E] with v h
    simp [b,h]
  have hc : ∀ᶠ v in cofinite, c v = 0 := by
    filter_upwards [coeffOrder_cofinite (classRatio E)] with v h
    simp [c,h]
  have hd : ∀ᶠ v in cofinite, d v = 0 := by
    filter_upwards [coeffOrder_cofinite (classRatio E)] with v h
    simp [d,h]
  have heq : (fun v => a v * 6) = fun v => b v+c v+d v := by
    funext v
    dsimp [a,b,c,d]
    linarith [primitive_sum_order E he v]
  have hh :
      primitiveCoeffNorm E ^ 6 =
        (orderProduct (fun v => primitiveMin v E))^5 *
        (orderProduct (fun v => max (coeffOrder v (classRatio E)) 0))^2 *
        (orderProduct (fun v => max (-coeffOrder v (classRatio E)) 0))^3 := by
    change (orderProduct a)^6 = _
    rw [← zpow_natCast]
    norm_num only [Nat.cast_ofNat]
    rw [← orderProduct_int_mul a 6 ha,heq,
      orderProduct_add _ _ (by filter_upwards [hb,hc] with v h₁ h₂; simp [h₁,h₂]) hd,
      orderProduct_add _ _ hb hc]
    dsimp [b,c,d]
    rw [orderProduct_int_mul _ _ (primitiveMin_cofinite E),
      orderProduct_int_mul _ _ ((coeffOrder_cofinite (classRatio E)).mono fun v h => by simp [h]),
      orderProduct_int_mul _ _ ((coeffOrder_cofinite (classRatio E)).mono fun v h => by simp [h])]
    norm_num
  have hU := classRatio_ne_zero E he
  have hp := orderProduct_positive_le_height hU
  have hn := orderProduct_negative_le_height hU
  have hp0 := orderProduct_pos (fun v => max (coeffOrder v (classRatio E)) 0)
    ((coeffOrder_cofinite (classRatio E)).mono fun v h => by simp [h])
  have hn0 := orderProduct_pos (fun v => max (-coeffOrder v (classRatio E)) 0)
    ((coeffOrder_cofinite (classRatio E)).mono fun v h => by simp [h])
  have hg := orderProduct_pos (primitiveMin · E) (primitiveMin_cofinite E)
  have h6 : primitiveCoeffNorm E ^ 6 ≤ correctedHeight E ^ 5 := by
    rw [hh,correctedHeight,minProduct_eq,mul_pow]
    have hprod := mul_le_mul (pow_le_pow_left₀ hp0.le hp 2)
      (pow_le_pow_left₀ hn0.le hn 3) (pow_nonneg hn0.le _) (by positivity)
    calc
      _ = (orderProduct (primitiveMin · E))^5 *
          ((orderProduct (fun v => max (coeffOrder v (classRatio E)) 0))^2 *
           (orderProduct (fun v => max (-coeffOrder v (classRatio E)) 0))^3) := by ring
      _ ≤ (orderProduct (primitiveMin · E))^5 *
          (Height.mulHeight₁ (classRatio E)^2 * Height.mulHeight₁ (classRatio E)^3) :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg hg.le _)
      _ = _ := by ring
  have hH : 0 < correctedHeight E := zero_lt_one.trans_le (correctedHeight_one_le E)
  have hh' := Real.rpow_le_rpow (pow_nonneg (primitiveCoeffNorm_pos E).le _) h6
    (by norm_num : (0:ℝ) ≤ 1/6)
  rw [← Real.rpow_natCast_mul (primitiveCoeffNorm_pos E).le,
    ← Real.rpow_natCast_mul hH.le] at hh'
  norm_num at hh'
  exact hh'

theorem coeffOrder_neg (v : FinitePrime K) (x : K) : coeffOrder v (-x) = coeffOrder v x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h := coeffOrder_pow v (neg_ne_zero.mpr hx) 2
    rw [neg_sq, coeffOrder_pow v hx] at h
    norm_num at h
    omega

theorem coeffOrder_two_three (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    coeffOrder v (2:K) = 0 ∧ coeffOrder v (3:K) = 0 := by
  have h2 : (2:𝓞 K) ∉ v.asIdeal := fun h => hv (by
    have := v.asIdeal.mul_mem_left (3:𝓞 K) h
    convert this using 1
    norm_num)
  have h3 : (3:𝓞 K) ∉ v.asIdeal := fun h => hv (by
    have := v.asIdeal.mul_mem_left (2:𝓞 K) h
    convert this using 1
    norm_num)
  constructor
  · have h := coeffOrder_eq_zero_of_not_mem v h2
    change coeffOrder v ((algebraMap (𝓞 K) K) (2:ℕ)) = 0 at h
    rwa [map_natCast] at h
  · have h := coeffOrder_eq_zero_of_not_mem v h3
    change coeffOrder v ((algebraMap (𝓞 K) K) (3:ℕ)) = 0 at h
    rwa [map_natCast] at h

theorem coeffOrder_tame_constants (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    coeffOrder v (-4/27 : K) = 0 ∧ coeffOrder v (27:K) = 0 ∧
    coeffOrder v (-16:K) = 0 := by
  obtain ⟨h2,h3⟩ := coeffOrder_two_three v hv
  have ha : coeffOrder v (4:K) = 0 := by
    rw [show (4:K) = 2^2 by norm_num,coeffOrder_pow v (by norm_num),h2]; norm_num
  have hb : coeffOrder v (27:K) = 0 := by
    rw [show (27:K) = 3^3 by norm_num,coeffOrder_pow v (by norm_num),h3]; norm_num
  have hc : coeffOrder v (16:K) = 0 := by
    rw [show (16:K) = 2^4 by norm_num,coeffOrder_pow v (by norm_num),h2]; norm_num
  exact ⟨by rw [coeffOrder_div v (by norm_num) (by norm_num),coeffOrder_neg,ha,hb]; ring,
    hb,by rw [coeffOrder_neg,hc]⟩

theorem markedRatio_order_tame (E : IsoClass K) (he : regularClass E = true)
    (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    coeffOrder v (markedRatio E) = 3*primitiveAOrder v E - 2*primitiveBOrder v E := by
  rw [markedRatio,coeffOrder_mul v (by norm_num) (classRatio_ne_zero E he),
    (coeffOrder_tame_constants v hv).1,zero_add,ratio_order_eq E he]

theorem one_sub_markedRatio_order_tame (E : IsoClass K) (he : regularClass E = true)
    (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    coeffOrder v (1-markedRatio E) = primitiveDisc v E - 2*primitiveBOrder v E := by
  obtain ⟨ha,hb⟩ := (regularClass_out E).mp he
  have hd : (shortCurve E.out).Δ ≠ 0 := (shortCurve E.out).Δ'.ne_zero
  have hf : 4*E.out.val.1^3+27*E.out.val.2^2 ≠ 0 := E.out.property
  have hratio : (1-markedRatio E) =
      (4*E.out.val.1^3+27*E.out.val.2^2)/(27*E.out.val.2^2) := by
    rw [markedRatio,classRatio_out,pairRatio]
    field_simp
    ring
  have hdisc : primitiveDisc v E = ordPrime K v (shortCurve E.out).Δ' - 12*contentOrder v E.out := by
    conv_lhs => rw [← Quotient.out_eq E]
    rfl
  have hval : ordPrime K v (shortCurve E.out).Δ' =
      coeffOrder v (4*E.out.val.1^3+27*E.out.val.2^2) := by
    rw [← coeffOrder_unit,show ((shortCurve E.out).Δ' : K) = (shortCurve E.out).Δ from rfl,
      shortCurve_discriminant,coeffOrder_mul v (by norm_num) hf,(coeffOrder_tame_constants v hv).2.2,
      zero_add]
  rw [hratio,coeffOrder_div v hf (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)),
    coeffOrder_mul v (by norm_num) (pow_ne_zero _ hb), (coeffOrder_tame_constants v hv).2.1,
    coeffOrder_pow v hb,hdisc,hval,primitiveBOrder]
  push_cast
  ring

end SelmerRank
