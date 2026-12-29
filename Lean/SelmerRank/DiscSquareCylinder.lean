import SelmerRank.RawNegativeCount
import SelmerRank.RawRecordPrecision
import SelmerRank.WeightedCellSample

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter WeierstrassCurve
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def discSquareCylinder {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (J : Finset (FinitePrime K)) : LocalCylinderData (S ∪ J) where
  precision := fun v => if hv : v.val ∈ S then C.precision ⟨v.val,hv⟩ else 2
  region := fun v => if hv : v.val ∈ S then C.region ⟨v.val,hv⟩ else rawDiscTail v.val 2
  stable := by
    intro v p q he
    split_ifs at he ⊢ with hv
    · exact C.stable ⟨v.val,hv⟩ p q he
    · exact rawDiscTail_congruent v.val le_rfl he

theorem discSquareCylinder_norm {S : Finset (FinitePrime K)}
    (C : LocalCylinderData S) (J : Finset (FinitePrime K))
    (hJ : Disjoint S J) :
    excessNorm (cylinderModulus (discSquareCylinder C J)) =
      excessNorm (cylinderModulus C)*(primeSetNorm J)^2 := by
  rw [cylinderModulus_norm,cylinderModulus_norm]
  let f : FinitePrime K → ℝ := fun v => primeNorm v^(if hv : v ∈ S then C.precision ⟨v,hv⟩ else 2)
  change (∏ v ∈ (S∪J).attach, f v.val) = (∏ v ∈ S.attach, primeNorm v.val^(C.precision v)) * (primeSetNorm J)^2
  rw [Finset.prod_attach (S∪J) f,Finset.prod_union hJ,primeSetNorm,← Finset.prod_pow]
  rw [← Finset.prod_attach S f]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [f,v.property]
  · apply Finset.prod_congr rfl
    intro v hv
    have hn : v ∉ S := fun hs => Finset.disjoint_left.mp hJ hs hv
    simp [f,hn]

theorem discSquareCylinder_mass {S : Finset (FinitePrime K)}
    (C : LocalCylinderData S) (J : Finset (FinitePrime K))
    (hJ : Disjoint S J) :
    cylinderMass (discSquareCylinder C J) =
      cylinderMass C*∏ v ∈ J, (localPairHaar v).real (rawDiscTail v 2) := by
  unfold cylinderMass
  let f : FinitePrime K → ℝ := fun v => (localPairHaar v).real
    (if hv : v ∈ S then C.region ⟨v,hv⟩ else rawDiscTail v 2)
  change ∏ v ∈ (S∪J).attach, f v.val = _
  rw [Finset.prod_attach,Finset.prod_union hJ,← Finset.prod_attach]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [f,v.property]
  · apply Finset.prod_congr rfl
    intro v hv
    simp only [f,dite_eq_right (show ¬ v ∈ S from fun hs => Finset.disjoint_left.mp hJ hs hv)]


theorem prescribedLocalPair_discOrder (a c : IntegralContent K) (p : Pair K)
    (v : FinitePrime K)
    (h : contentIdeal p = (a.val : NFFractionalIdeal K)*(c.val : NFFractionalIdeal K)) :
    (localNatOrder v (localDiscriminant v (prescribedLocalPair a c p v h)) : ℤ) =
      rawDiscOrder p v - 12*contentAt a v := by
  unfold prescribedLocalPair
  rw [← completionOrder_localNatOrder v _ (localDisc_nonzero v _ (integralLocalPair_nonsingular v _ _)),
    ← localEquation_disc,integralLocalPair_equation]
  change completionOrder v (((shortCurve (normalizedAt a v p)).map (algebraMap K (LocalField v))).Δ) = _
  rw [map_Δ,completionOrder_algebraMap v (show (shortCurve (normalizedAt a v p)).Δ ≠ 0 from (shortCurve (normalizedAt a v p)).Δ'.ne_zero),
    show (shortCurve (normalizedAt a v p)).Δ = ((shortCurve (normalizedAt a v p)).Δ' : K) from rfl,
    coeffOrder_unit,normalizedAt,discOrder_twistPair,ordPrime_pow,ordPrime_zpow,globalUniformizer_order]
  unfold rawDiscOrder
  ring

theorem prescribedLocalPair_discTail (a c : IntegralContent K) (p : Pair K)
    (v : FinitePrime K)
    (h : contentIdeal p = (a.val : NFFractionalIdeal K)*(c.val : NFFractionalIdeal K)) (j : ℕ) :
    prescribedLocalPair a c p v h ∈ rawDiscTail v j ↔
      (j : ℤ) ≤ rawDiscOrder p v - 12*contentAt a v := by
  change localDiscriminant v _ ∈ localResidueIdeal v j ↔ _
  have hn : localDiscriminant v (prescribedLocalPair a c p v h) ≠ 0 :=
    localDisc_nonzero v _ (integralLocalPair_nonsingular v _ _)
  rw [localResidueIdeal_iff,or_iff_right hn, ← Int.ofNat_le, prescribedLocalPair_discOrder]

theorem rawDiscSquareCylinder_test {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (J : Finset (FinitePrime K)) (hJ : Disjoint S J)
    (a : IntegralContent K) (ha : contentSupport a ⊆ S)
    (p : Pair K) (hp : contentIdeal p ≤ (a.val : NFFractionalIdeal K)) :
    rawResidueTuple a (S∪J) (discSquareCylinder C J).precision p ∈ cylinderTuples (discSquareCylinder C J) ↔
      rawResidueTuple a S C.precision p ∈ cylinderTuples C ∧ J ⊆ rawRecordedPrimes p \ S := by
  rw [rawCylinder_test _ a p hp,rawCylinder_test _ a p hp]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro v
      simpa only [discSquareCylinder,dite_eq_left v.property] using h ⟨v.val,Finset.mem_union_left _ v.property⟩
    · intro v hv
      have hn : v ∉ S := fun hs => Finset.disjoint_left.mp hJ hs hv
      have ht := h ⟨v,Finset.mem_union_right _ hv⟩
      simp only [discSquareCylinder,dite_eq_right hn,prescribedLocalPair_discTail,
        contentAt_zero_of_not_mem a v (fun hv => hn (ha hv)),mul_zero,sub_zero] at ht
      exact Finset.mem_sdiff.mpr ⟨(rawRecordedPrimes_mem p v).mpr ht,hn⟩
  · rintro ⟨h,hb⟩ v
    by_cases hv : v.val ∈ S
    · simpa only [discSquareCylinder,dite_eq_left hv] using h ⟨v.val,hv⟩
    · have hj := hb ((Finset.mem_union.mp v.property).resolve_left hv)
      simp only [discSquareCylinder,dite_eq_right hv,prescribedLocalPair_discTail,
        contentAt_zero_of_not_mem a v.val (fun hw => hv (ha hw)),mul_zero,sub_zero]
      have ht := (rawRecordedPrimes_mem p v.val).mp (Finset.mem_sdiff.mp hj).1
      omega

def rawSquareFreeOutside {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) : Finset (Pair K) :=
  (rawCylinderBase C a Z W s).filter fun p => rawRecordedPrimes p ⊆ S

def rawDiscSquareTerm {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (J : Finset (FinitePrime K))
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) : ℝ :=
  if Disjoint S J then (-1:ℝ)^J.card*rawCylinderCount (discSquareCylinder C J) a Z W s else 0

theorem rawDiscSquareTerm_eq {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (J : Finset (FinitePrime K))
    (a : IntegralContent K) (ha : contentSupport a ⊆ S) (Z W : ℝ) (s : RealPlaces K → Bool) :
    rawDiscSquareTerm C J a Z W s =
      ∑ p ∈ rawCylinderBase C a Z W s,
        if J ⊆ rawRecordedPrimes p \ S then (-1:ℝ)^J.card else 0 := by
  by_cases hJ : Disjoint S J
  · rw [rawDiscSquareTerm,ite_eq_left hJ,rawCylinderCount_card]
    have he : (rawPairs a Z).filter (fun p =>
        rawResidueTuple a (S∪J) (discSquareCylinder C J).precision p ∈ cylinderTuples (discSquareCylinder C J) ∧
        pairHeightAt a p*archDiscriminantRatio p < W ∧ archSigns (archPairOf p) = s) =
        (rawCylinderBase C a Z W s).filter (fun p => J ⊆ rawRecordedPrimes p \ S) := by
      ext p
      simp only [rawCylinderBase,Finset.mem_filter]
      constructor
      · rintro ⟨hp,ht,hw,hs⟩
        obtain ⟨hc,hb⟩ := (rawDiscSquareCylinder_test C J hJ a ha p ((mem_rawPairs a Z p).mp hp).2.2.2.1).mp ht
        exact ⟨⟨hp,hc,hw,hs⟩,hb⟩
      · rintro ⟨⟨hp,hc,hw,hs⟩,hb⟩
        exact ⟨hp,(rawDiscSquareCylinder_test C J hJ a ha p ((mem_rawPairs a Z p).mp hp).2.2.2.1).mpr ⟨hc,hb⟩,hw,hs⟩
    rw [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  · rw [rawDiscSquareTerm,ite_eq_right hJ]
    symm
    apply Finset.sum_eq_zero
    intro p _
    rw [ite_eq_right]
    intro hh
    exact hJ (Finset.disjoint_left.mpr fun v hv hj => (Finset.mem_sdiff.mp (hh hj)).2 hv)


end SelmerRank
