import SelmerRank.RawRecordSaving

set_option autoImplicit false
noncomputable section
open WeierstrassCurve NumberField Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawRecordedPrimes (p : Pair K) : Finset (FinitePrime K) :=
  ((eventually_cofinite.mp (ordPrime_cofinite (shortCurve p).Δ')).toFinset).filter
    (fun v => 2 ≤ rawDiscOrder p v)

theorem rawRecordedPrimes_mem (p : Pair K) (v : FinitePrime K) :
    v ∈ rawRecordedPrimes p ↔ 2 ≤ rawDiscOrder p v := by
  simp only [rawRecordedPrimes,Finset.mem_filter,Set.Finite.mem_toFinset]
  change (_ ≠ 0 ∧ 2 ≤ rawDiscOrder p v) ↔ _
  unfold rawDiscOrder
  omega

theorem rawDiscOrder_nonneg (a : IntegralContent K) (Z : ℝ) (p : Pair K) (hp : p ∈ rawPairs a Z)
    (v : FinitePrime K) : 0 ≤ rawDiscOrder p v := by
  have hc := excessContent_spec a p (mem_rawPairs a Z p |>.mp hp |>.2.2.2.1)
  have hco := excess_content_order a _ p v hc
  rw [normalizedAt_content] at hco
  have h₁ := contentAt_nonneg a v
  have h₂ := contentAt_nonneg (excessContent a p) v
  have h₃ := primitiveDisc_nonneg v (pairClass p)
  change 0 ≤ rawDiscOrder p v-12*contentOrder v p at h₃
  omega

theorem rawDiscNorm_bound (a : IntegralContent K) (Z : ℝ) (p : Pair K) (hp : p ∈ rawPairs a Z) :
    orderProduct (rawDiscOrder p) ≤ (496:ℝ)^Module.finrank ℚ K*(excessNorm a)^12*Z := by
  have he : orderProduct (rawDiscOrder p) = archHeight p*archDiscriminantRatio p := by
    rw [← show (fun v => coeffOrder v (shortCurve p).Δ) = rawDiscOrder p from by
      funext v
      exact coeffOrder_unit v (shortCurve p).Δ',
      ← arch_product_eq_orderProduct (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero)]
    unfold archHeight archDiscriminantRatio
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [← mul_pow]
    congr 1
    have hm : 0 < max (v p.val.1^3) (v p.val.2^2) :=
      (pow_pos (InfinitePlace.pos_iff.mpr (mem_rawPairs a Z p |>.mp hp |>.1)) _).trans_le (le_max_left _ _)
    exact (mul_div_cancel₀ _ hm.ne').symm
  rw [he]
  have hh := (mem_rawPairs a Z p).mp hp |>.2.2.2.2
  have ha : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  have hH : archHeight p ≤ Z*(excessNorm a)^12 := ((div_lt_iff₀ (pow_pos ha _)).mp hh).le
  have hA := archDiscriminantRatio_pos p
  calc
    _ ≤ (Z*(excessNorm a)^12)*((496:ℝ)^Module.finrank ℚ K) :=
      mul_le_mul hH (archDiscriminantRatio_le p) hA.le (by
        have hz := (mem_rawPairs a Z p).mp hp |>.2.2.2.2
        have hn : 0 ≤ pairHeightAt a p := by
          rw [pairHeightAt,← archPairHeight_pair]
          positivity [archPairHeight_nonneg (archPairOf p)]
        exact mul_nonneg (hn.trans hz.le) (by positivity))
    _ = _ := by ring

theorem rawRecordedPrimes_norm_le (a : IntegralContent K) (Z : ℝ) (p : Pair K) (hp : p ∈ rawPairs a Z) :
    primeSetNorm (rawRecordedPrimes p) ≤ orderProduct (rawDiscOrder p) := by
  let S := rawRecordedPrimes p
  have hS : ∀ᶠ v in cofinite, v ∉ S := eventually_cofinite.mpr (by
    apply S.finite_toSet.subset
    intro v hv
    exact not_not.mp hv)
  have hle := orderProduct_mono (fun v => if v ∈ S then (1:ℤ) else 0) (rawDiscOrder p)
    (hS.mono fun v hv => by simp [hv]) (ordPrime_cofinite (shortCurve p).Δ') (fun v => by
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv]
        exact (by decide : (1:ℤ) ≤ 2).trans ((rawRecordedPrimes_mem p v).mp hv)
      · rw [ite_eq_right hv]
        exact rawDiscOrder_nonneg a Z p hp v)
  rw [orderProduct_indicator] at hle
  simpa [S,primeSetNorm] using hle

theorem rawRecordTermCount_bound (a : IntegralContent K) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 0 < Z → ∀ p ∈ rawPairs a Z,
      (3:ℝ)^(rawRecordedPrimes p).card ≤ C*Z^ε := by
  obtain ⟨C,hC,hb⟩ := three_pow_primeSet_small_exponent (K:=K) ε hε
  let A := (496:ℝ)^Module.finrank ℚ K*(excessNorm a)^12
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C*A^ε,by positivity,fun Z hZ p hp => ?_⟩
  calc
    _ ≤ C*(primeSetNorm (rawRecordedPrimes p))^ε := hb _
    _ ≤ C*(A*Z)^ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (primeSetNorm_pos _).le ((rawRecordedPrimes_norm_le a Z p hp).trans (rawDiscNorm_bound a Z p hp)) hε.le) hC.le
    _ = _ := by rw [Real.mul_rpow hA hZ.le,mul_assoc]

theorem rawRecordNorm_weighted_saving (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (a : IntegralContent K) (S : Finset (FinitePrime K))
    (hS : wildPlaces K ∪ contentSupport a ⊆ S) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      ∑ p ∈ (rawPairs a Z).filter (fun p => orderProduct (recordFixedOrder a S)*Z^b < rawRecordNorm S p),
        (3:ℝ)^(rawRecordedPrimes p).card ≤ C*Z^(5/6-b/104) := by
  obtain ⟨C,hC₀,hC'⟩ := rawRecordNorm_powerSaving hA hC a S hS b hb
  obtain ⟨D,hD,hD'⟩ := rawRecordTermCount_bound a (b/104) (by positivity)
  refine ⟨C*D,by positivity,fun Z hZ => ?_⟩
  let T := (rawPairs a Z).filter (fun p => orderProduct (recordFixedOrder a S)*Z^b < rawRecordNorm S p)
  have hZ0 := zero_lt_one.trans_le hZ
  calc
    _ ≤ ∑ _p ∈ T, D*Z^(b/104) := Finset.sum_le_sum fun p hp => hD' Z hZ0 p (Finset.mem_filter.mp hp).1
    _ = (T.card:ℝ)*(D*Z^(b/104)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C*Z^(5/6-b/52)*(D*Z^(b/104)) := mul_le_mul_of_nonneg_right (hC' Z hZ) (by positivity)
    _ = _ := by
      rw [show C*Z^(5/6-b/52)*(D*Z^(b/104)) = C*D*(Z^(5/6-b/52)*Z^(b/104)) by ring,← Real.rpow_add hZ0]
      congr 2
      ring

end SelmerRank
