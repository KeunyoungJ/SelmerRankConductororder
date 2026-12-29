import SelmerRank.NegativeCylinder

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawCylinderBase {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) : Finset (Pair K) :=
  (rawPairs a Z).filter fun p =>
    rawResidueTuple a S C.precision p ∈ cylinderTuples C ∧
      pairHeightAt a p*archDiscriminantRatio p < W ∧ archSigns (archPairOf p) = s

def rawOutsideGoodSet (hC : LocalConductorInput K) {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) : Finset (Pair K) :=
  (rawCylinderBase C a Z W s).filter fun p => sieveBad hC (pairClass p) (excessContent a p) ⊆ S

theorem rawCylinder_test {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (p : Pair K) (hp : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) :
    rawResidueTuple a S C.precision p ∈ cylinderTuples C ↔
      ∀ v : S, prescribedLocalPair a (excessContent a p) p v.val (excessContent_spec a p hp) ∈ C.region v := by
  rw [rawResidueTuple,dite_eq_left hp,cylinderTuples_test]
  apply forall_congr'
  intro v
  rw [coefficientLocalPair_eq a _ p v.val (excessContent_spec a p hp) hp]

theorem rawNegativeCylinder_test (hC : LocalConductorInput K) {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (hS : wildPlaces K ⊆ S) (J : Finset (FinitePrime K)) (hJ : Disjoint S J)
    (a : IntegralContent K) (p : Pair K) (hp : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) :
    rawResidueTuple a (S∪J) (negativeCylinder hC C hS J).precision p ∈ cylinderTuples (negativeCylinder hC C hS J) ↔
      rawResidueTuple a S C.precision p ∈ cylinderTuples C ∧ J ⊆ sieveBad hC (pairClass p) (excessContent a p) \ S := by
  rw [rawCylinder_test _ a p hp,rawCylinder_test _ a p hp]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro v
      have hv := h ⟨v.val,Finset.mem_union_left _ v.property⟩
      simpa only [negativeCylinder,dite_eq_left v.property] using hv
    · intro v hv
      have hn : v ∉ S := fun hh => Finset.disjoint_left.mp hJ hh hv
      have h' := h ⟨v,Finset.mem_union_right _ hv⟩
      have he : prescribedLocalPair a (excessContent a p) p v (excessContent_spec a p hp) ∉ localQuotientStratum hC v 0 := by
        simpa only [negativeCylinder,dite_eq_right hn,Set.mem_compl_iff] using h'
      exact Finset.mem_sdiff.mpr ⟨(sieveBad_actual hC a _ p v _).mpr he,hn⟩
  · rintro ⟨h,hb⟩ v
    by_cases hv : v.val ∈ S
    · simpa only [negativeCylinder,dite_eq_left hv] using h ⟨v.val,hv⟩
    · have hj := (hb ((Finset.mem_union.mp v.property).resolve_left hv))
      simpa only [negativeCylinder,dite_eq_right hv,Set.mem_compl_iff] using
        (sieveBad_actual hC a _ p v.val _).mp (Finset.mem_sdiff.mp hj).1

def rawNegativeTerm (hC : LocalConductorInput K) {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (hS : wildPlaces K ⊆ S) (J : Finset (FinitePrime K))
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) : ℝ :=
  if Disjoint S J then (-1:ℝ)^J.card*rawCylinderCount (negativeCylinder hC C hS J) a Z W s else 0

theorem rawNegativeTerm_eq (hC : LocalConductorInput K) {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (hS : wildPlaces K ⊆ S) (J : Finset (FinitePrime K))
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) :
    rawNegativeTerm hC C hS J a Z W s =
      ∑ p ∈ rawCylinderBase C a Z W s,
        if J ⊆ sieveBad hC (pairClass p) (excessContent a p) \ S then (-1:ℝ)^J.card else 0 := by
  by_cases hJ : Disjoint S J
  · rw [rawNegativeTerm,ite_eq_left hJ,rawCylinderCount_card]
    have he : (rawPairs a Z).filter (fun p =>
        rawResidueTuple a (S∪J) (negativeCylinder hC C hS J).precision p ∈ cylinderTuples (negativeCylinder hC C hS J) ∧
        pairHeightAt a p*archDiscriminantRatio p < W ∧ archSigns (archPairOf p) = s) =
        (rawCylinderBase C a Z W s).filter (fun p => J ⊆ sieveBad hC (pairClass p) (excessContent a p) \ S) := by
      ext p
      simp only [rawCylinderBase,Finset.mem_filter]
      constructor
      · rintro ⟨hp,ht,hw,hs⟩
        obtain ⟨hc,hb⟩ := (rawNegativeCylinder_test hC C hS J hJ a p ((mem_rawPairs a Z p).mp hp).2.2.2.1).mp ht
        exact ⟨⟨hp,hc,hw,hs⟩,hb⟩
      · rintro ⟨⟨hp,hc,hw,hs⟩,hb⟩
        exact ⟨hp,(rawNegativeCylinder_test hC C hS J hJ a p ((mem_rawPairs a Z p).mp hp).2.2.2.1).mpr ⟨hc,hb⟩,hw,hs⟩
    rw [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  · rw [rawNegativeTerm,ite_eq_right hJ]
    symm
    apply Finset.sum_eq_zero
    intro p _
    rw [ite_eq_right]
    intro hh
    exact hJ (Finset.disjoint_left.mpr fun v hv hj => (Finset.mem_sdiff.mp (hh hj)).2 hv)

theorem rawNegativeTruncation (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    {r : ℝ} (hr : 1 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : Finset (FinitePrime K)) (C : LocalCylinderData S)
      (hS : wildPlaces K ⊆ S) (a : IntegralContent K) (Z W Y : ℝ) (s : RealPlaces K → Bool), 0 < Z → 1 ≤ Y →
      |((rawOutsideGoodSet hC C a Z W s).card:ℝ) - ∑ J ∈ negativeCutoff K Y, rawNegativeTerm hC C hS J a Z W s| ≤
        B*Z^(r-1/6)/Y^(1/2:ℝ) := by
  obtain ⟨B,hB,hbound⟩ := rawPairMoment hA hC hr
  let D := (3:ℝ)^(smallPrimes_finite K 8).toFinset.card
  refine ⟨D*B,by positivity,?_⟩
  intro S C hS a Z W Y s hZ hY
  let T := rawCylinderBase C a Z W s
  let bad := fun p : Pair K => sieveBad hC (pairClass p) (excessContent a p) \ S
  have he : ((rawOutsideGoodSet hC C a Z W s).card:ℝ) = ∑ p ∈ T, negativeSum (bad p) := by
    simp_rw [negativeSum,alternating_powerset,bad,Finset.sdiff_eq_empty_iff_subset]
    rw [rawOutsideGoodSet,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> norm_num
  rw [he]
  simp_rw [rawNegativeTerm_eq]
  rw [Finset.sum_comm]
  simp_rw [← negativeTruncated_reindex]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ T, D*(sieveBudget hC (pairClass p) (excessContent a p))^r/Y^(1/2:ℝ) :=
      Finset.sum_le_sum fun p _ => negativeTruncated_error hC _ _ _ Finset.sdiff_subset hY hr.le
    _ = D*(∑ p ∈ T, (sieveBudget hC (pairClass p) (excessContent a p))^r)/Y^(1/2:ℝ) := by
      rw [Finset.mul_sum,Finset.sum_div]
    _ ≤ D*(B*Z^(r-1/6))/Y^(1/2:ℝ) := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left _ (by positivity)) (by positivity)
      apply hbound a Z T (excessContent a) hZ
      intro p hp
      obtain ⟨ha,hb,hR,hc,hH⟩ := (mem_rawPairs a Z p).mp (Finset.mem_filter.mp hp).1
      exact ⟨ha,hb,hR,excessContent_spec a p hc,hH.le⟩
    _ = _ := by ring

end SelmerRank
