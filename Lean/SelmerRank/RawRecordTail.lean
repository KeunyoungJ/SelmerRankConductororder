import SelmerRank.RawRecordBound

set_option autoImplicit false
noncomputable section
open Filter NumberField
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawPairBudget (hC : LocalConductorInput K) (a : IntegralContent K) (p : Pair K) : ℝ :=
  excessNorm (excessContent a p)*((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ)

theorem rawPairBudget_tail (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (Z T : ℝ), 0 < Z → 0 < T →
      (((rawPairs a Z).filter fun p => T < rawPairBudget hC a p).card:ℝ) ≤ C*Z^(s-1/6)/T^s := by
  obtain ⟨C,hC0,hbound⟩ := rawPairMoment hA hC hs
  refine ⟨C,hC0,fun a Z T hZ hT => ?_⟩
  let U := (rawPairs a Z).filter fun p => T < rawPairBudget hC a p
  have hb := hbound a Z U (excessContent a) hZ (fun p hp => by
    obtain ⟨ha,hb,hr,hc,hH⟩ := (mem_rawPairs a Z p).mp (Finset.mem_filter.mp hp).1
    exact ⟨ha,hb,hr,excessContent_spec a p hc,hH.le⟩)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
  calc
    (U.card:ℝ)*T^s = ∑ _ ∈ U, T^s := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ U, (rawPairBudget hC a p)^s := Finset.sum_le_sum fun p hp =>
      Real.rpow_le_rpow hT.le (Finset.mem_filter.mp hp).2.le (by linarith)
    _ ≤ _ := hb

theorem commonPrimeIdeal_tail (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z T : ℝ, 0 < Z → 0 < T →
      (((rawPairs a Z).filter fun p => T < excessNorm (commonPrimeIdeal p)).card:ℝ) ≤
        C*Z^(5/6:ℝ)/T^(1/2:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := rawIdealDivisible_bound a
  let f (I : IntegralContent K) := 1/(excessNorm I)^(3/2:ℝ)
  have hs : Summable f := integralContent_norm_series (by norm_num)
  have hsum : 0 ≤ ∑' I, f I := tsum_nonneg fun I => by dsimp [f]; positivity [excessNorm_one_le I]
  refine ⟨C*(∑' I, f I),mul_nonneg hC hsum,fun Z T hZ hT => ?_⟩
  let U := (rawPairs a Z).filter fun p => T < excessNorm (commonPrimeIdeal p)
  let V := U.image commonPrimeIdeal
  have hV (I : IntegralContent K) (hI : I ∈ V) : T < excessNorm I := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hI
    exact (Finset.mem_filter.mp hp).2
  have hcard (I : IntegralContent K) :
      ((U.filter fun p => commonPrimeIdeal p = I).card:ℝ) ≤ C*Z^(5/6:ℝ)/excessNorm I^2 := by
    apply le_trans _ (hbound Z I hZ)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hp
    rw [← he]
    exact commonPrimeIdeal_divides a Z p (Finset.mem_filter.mp hu).1
  have hT' : 0 < T^(1/2:ℝ) := Real.rpow_pos_of_pos hT _
  calc
    (U.card:ℝ) = ∑ I ∈ V, ((U.filter fun p => commonPrimeIdeal p = I).card:ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem commonPrimeIdeal hp)
    _ ≤ ∑ I ∈ V, C*Z^(5/6:ℝ)/excessNorm I^2 := Finset.sum_le_sum fun I _ => hcard I
    _ ≤ ∑ I ∈ V, (C*Z^(5/6:ℝ)/T^(1/2:ℝ))*f I := by
      apply Finset.sum_le_sum
      intro I hI
      have hI0 := zero_lt_one.trans_le (excessNorm_one_le I)
      have he : excessNorm I^2 = (excessNorm I)^(1/2:ℝ)*(excessNorm I)^(3/2:ℝ) := by
        rw [← Real.rpow_add hI0,show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_ofNat]
      dsimp [f]
      rw [he,div_mul_div_comm,mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT.le (hV I hI).le (by norm_num)) (by positivity))
    _ = (C*Z^(5/6:ℝ)/T^(1/2:ℝ))*(∑ I ∈ V, f I) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      have hh := hs.sum_le_tsum V (fun I _ => by dsimp [f]; positivity [excessNorm_one_le I])
      calc
        _ ≤ (C*Z^(5/6:ℝ)/T^(1/2:ℝ))*(∑' I, f I) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by ring

theorem rawRecordNorm_tail (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z Y : ℝ, 0 < Z → 0 < Y →
      (((rawPairs a Z).filter fun p => orderProduct (recordFixedOrder a S)*Y < rawRecordNorm S p).card:ℝ) ≤
        C*(Z^(s-1/6)/Y^(s/26)+Z^(5/6:ℝ)/Y^(1/8:ℝ)) := by
  obtain ⟨C,hC0,hbudget⟩ := rawPairBudget_tail hA hC hs
  obtain ⟨D,hD0,hcommon⟩ := commonPrimeIdeal_tail a
  refine ⟨C+D,by positivity,fun Z Y hZ hY => ?_⟩
  let U := (rawPairs a Z).filter fun p => Y^(1/26:ℝ) < rawPairBudget hC a p
  let V := (rawPairs a Z).filter fun p => Y^(1/4:ℝ) < excessNorm (commonPrimeIdeal p)
  have hsub : (rawPairs a Z).filter (fun p => orderProduct (recordFixedOrder a S)*Y < rawRecordNorm S p) ⊆ U∪V := by
    intro p hp
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb,_,hc,_⟩ := (mem_rawPairs a Z p).mp hp
    have hbnd := rawRecordNorm_le hC a (excessContent a p) S hS p ha hb (excessContent_spec a p hc)
    let t := excessNorm (excessContent a p)
    let d := ((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ)
    let j := excessNorm (commonPrimeIdeal p)
    let C₀ := orderProduct (recordFixedOrder a S)
    have h0 := orderProduct_pos _ (recordFixedOrder_cofinite a S)
    have ht := excessNorm_one_le (excessContent a p)
    have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast Nat.succ_le_of_lt (conductorQuotient_norm_pos hC (pairClass p))
    have hj := excessNorm_one_le (commonPrimeIdeal p)
    change rawRecordNorm S p ≤ C₀*t^13*d^3*j^2 at hbnd
    by_contra hn
    have hU : t*d ≤ Y^(1/26:ℝ) := le_of_not_gt fun hh => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hh⟩))
    have hV : j ≤ Y^(1/4:ℝ) := le_of_not_gt fun hh => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hh⟩))
    have hd' : d^3 ≤ d^13 := pow_le_pow_right₀ hd (by decide)
    have hh : t^13*d^3 ≤ (t*d)^13 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
    have hU' : (t*d)^13 ≤ Y^(1/2:ℝ) := by
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ t*d) hU 13
      rwa [← Real.rpow_mul_natCast hY.le,show (1/26:ℝ)*(13:ℕ)=1/2 by norm_num] at he
    have hV' : j^2 ≤ Y^(1/2:ℝ) := by
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ j) hV 2
      rwa [← Real.rpow_mul_natCast hY.le,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num] at he
    apply hl.not_ge
    calc
      _ ≤ C₀*t^13*d^3*j^2 := hbnd
      _ = C₀*(t^13*d^3)*j^2 := by ring
      _ ≤ C₀*Y^(1/2:ℝ)*Y^(1/2:ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hh.trans hU') h0.le) hV' (by positivity) (by positivity)
      _ = C₀*Y := by rw [mul_assoc,← Real.rpow_add hY,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  have hU := hbudget a Z (Y^(1/26:ℝ)) hZ (by positivity)
  have hV := hcommon Z (Y^(1/4:ℝ)) hZ (by positivity)
  rw [← Real.rpow_mul hY.le,show (1/26:ℝ)*s=s/26 by ring] at hU
  rw [← Real.rpow_mul hY.le,show (1/4:ℝ)*(1/2)=1/8 by norm_num] at hV
  calc
    _ ≤ ((U∪V).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (U.card:ℝ)+V.card := by exact_mod_cast Finset.card_union_le U V
    _ ≤ C*Z^(s-1/6)/Y^(s/26)+D*Z^(5/6:ℝ)/Y^(1/8:ℝ) := add_le_add hU hV
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD0) (by positivity)
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) (by positivity)

end SelmerRank
