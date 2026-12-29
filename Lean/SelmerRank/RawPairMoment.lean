import SelmerRank.PairSieveSupport
import SelmerRank.IntegralContentSeries

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def excessNorm (c : IntegralContent K) : ℝ := c.val.absNorm

theorem excessNorm_one_le (c : IntegralContent K) : 1 ≤ excessNorm c := by
  unfold excessNorm
  exact_mod_cast Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors c)

omit [NumberField K] in
theorem pair_regular (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0) :
    regularClass (pairClass p) = true := by
  rw [regularClass_out]
  obtain ⟨u,hu⟩ := scale_eq_twistPair (Quotient.exact (Quotient.out_eq (pairClass p)).symm)
  rw [hu]
  exact ⟨mul_ne_zero (pow_ne_zero _ (u^2).ne_zero) ha,mul_ne_zero (pow_ne_zero _ (u^2).ne_zero) hb⟩

theorem pairClassFiber_bound (a c : IntegralContent K) (T : Finset (Pair K))
    (hT : ∀ p ∈ T, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
      contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K))
    (E : IsoClass K) :
    2 * (T.filter (fun p => pairClass p = E)).card ≤ Units.torsionOrder K := by
  let S := T.filter (fun p => pairClass p = E)
  by_cases hS : S.Nonempty
  · obtain ⟨p,hp⟩ := hS
    obtain ⟨hpT,hpE⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb,hr,hc⟩ := hT p hpT
    have hsub : S ⊆ torsionPairs p := by
      intro q hq
      obtain ⟨hqT,hqE⟩ := Finset.mem_filter.mp hq
      obtain ⟨_,_,hqr,hqc⟩ := hT q hqT
      exact (torsionPairs_spec p hr q).mpr
        ⟨Quotient.exact (hpE.trans hqE.symm),hc.trans hqc.symm,hqr⟩
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans_eq (torsionPairs_card p ha hb)
  · change 2 * S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

theorem rawPairMoment_fixed_excess (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a c : IntegralContent K) (Z : ℝ) (T : Finset (Pair K)),
      0 < Z →
      (∀ p ∈ T, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
        contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K) ∧ pairHeightAt a p ≤ Z) →
      ∑ p ∈ T, (excessNorm c * ((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ))^s ≤
        C * Z^(s-1/6) / (excessNorm c)^9 := by
  obtain ⟨C,hC0,hbound⟩ := pairSieveMoment hA hC hs
  let w := (Units.torsionOrder K:ℝ)/2
  have hw : 0 ≤ w := by positivity
  refine ⟨w*C,mul_nonneg hw hC0,?_⟩
  intro a c Z T hZ hT
  let U := T.image pairClass
  let f := fun E : IsoClass K => (excessNorm c * ((conductorQuotientIdeal hC E).absNorm:ℝ))^s
  have hcard (E : IsoClass K) : ((T.filter fun p => pairClass p = E).card:ℝ) ≤ w := by
    have h := pairClassFiber_bound a c T (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1,
      (hT p hp).2.2.1,(hT p hp).2.2.2.1⟩) E
    have hh : (2:ℝ)*((T.filter fun p => pairClass p = E).card:ℝ) ≤ Units.torsionOrder K := by exact_mod_cast h
    dsimp [w]
    linarith
  have hU (E : IsoClass K) (hE : E ∈ U) : regularClass E = true ∧
      (excessNorm c)^12 * correctedHeight E ≤ Z := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨ha,hb,_,hc,hz⟩ := hT p hp
    refine ⟨pair_regular p ha hb,?_⟩
    change (c.val.absNorm:ℝ)^12 * correctedHeight (Quotient.mk (scale K 2) p) ≤ Z
    rw [← pairHeightAt_eq a c p hc]
    exact hz
  change ∑ p ∈ T, f (pairClass p) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem pairClass hp)]
  calc
    _ = ∑ E ∈ U, ((T.filter fun p => pairClass p = E).card:ℝ) * f E := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ E ∈ U, w*f E := Finset.sum_le_sum fun E _ =>
      mul_le_mul_of_nonneg_right (hcard E) (by dsimp [f,excessNorm]; positivity)
    _ = w * ∑ E ∈ U, f E := (Finset.mul_sum _ _ _).symm
    _ ≤ w * (C * Z^(s-1/6) / (excessNorm c)^9) :=
      mul_le_mul_of_nonneg_left (hbound (excessNorm c) Z (excessNorm_one_le c) hZ U hU) hw
    _ = _ := by ring

/-- Sum the excess-content deduction over all such ideals. The region
can be any finite set satisfying the given height bound. -/
theorem rawPairMoment (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (Z : ℝ) (T : Finset (Pair K))
      (excess : Pair K → IntegralContent K), 0 < Z →
      (∀ p ∈ T, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
        contentIdeal p = (a.val:NFFractionalIdeal K)*((excess p).val:NFFractionalIdeal K) ∧ pairHeightAt a p ≤ Z) →
      ∑ p ∈ T, (excessNorm (excess p) * ((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ))^s ≤
        C * Z^(s-1/6) := by
  obtain ⟨C,hC0,hbound⟩ := rawPairMoment_fixed_excess hA hC hs
  let f := fun c : IntegralContent K => 1 / (excessNorm c)^9
  have hf : Summable f := by
    simpa only [f,excessNorm,Real.rpow_ofNat] using
      (integralContent_norm_series (K := K) (s := 9) (by norm_num))
  have hf0 : ∀ c, 0 ≤ f c := fun c => by dsimp [f,excessNorm]; positivity
  refine ⟨C * ∑' c, f c,mul_nonneg hC0 (tsum_nonneg hf0),?_⟩
  intro a Z T excess hZ hT
  let U := T.image excess
  rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem excess hp)]
  calc
    _ ≤ ∑ c ∈ U, C * Z^(s-1/6) / (excessNorm c)^9 := by
      apply Finset.sum_le_sum
      intro c hc
      have hh := hbound a c Z (T.filter fun p => excess p = c) hZ (by
        intro p hp
        obtain ⟨hpT,rfl⟩ := Finset.mem_filter.mp hp
        exact hT p hpT)
      refine le_trans (le_of_eq ?_) hh
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = C*Z^(s-1/6)*(∑ c ∈ U, f c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      dsimp [f]
      ring
    _ ≤ C*Z^(s-1/6)*(∑' c, f c) :=
      mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun c _ => hf0 c)) (by positivity)
    _ = _ := by ring

end SelmerRank
