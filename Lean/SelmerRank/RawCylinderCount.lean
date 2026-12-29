import SelmerRank.CylinderLatticeCount

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawCylinderResidueSet {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (r : CylinderTuple C) (Z W : ℝ) (s : RealPlaces K → Bool) : Finset (Pair K) :=
  (rawPairs a Z).filter fun p =>
    rawResidueTuple a S C.precision p = r ∧
      pairHeightAt a p*archDiscriminantRatio p < W ∧ archSigns (archPairOf p) = s

theorem rawCylinderResidueSet_card {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (r : CylinderTuple C) (Z W : ℝ) (s : RealPlaces K → Bool) :
    (rawCylinderResidueSet C a r Z W s).card =
      Nat.card (cylinderLatticeSet C a r ((excessNorm a)^12*Z) ((excessNorm a)^12*W) s) := by
  let T := rawCylinderResidueSet C a r Z W s
  let U := cylinderLatticeSet C a r ((excessNorm a)^12*Z) ((excessNorm a)^12*W) s
  have hmem (p : T) := (mem_rawPairs a Z p.val).mp (Finset.mem_filter.mp p.property).1
  let f : T → U := fun p => ⟨pairCoefficients a p.val (hmem p).2.2.2.1,by
    obtain ⟨ha,hb,hr,hc,hz⟩ := hmem p
    obtain ⟨ht,hw,hs⟩ := (Finset.mem_filter.mp p.property).2
    refine ⟨?_,?_⟩
    · rw [rawResidueTuple,dite_eq_left hc] at ht
      exact ht
    · rw [coefficientArch_pair]
      exact ⟨(archCut_pair_iff a p.val Z W ha hb).mpr ⟨hr,hz,hw⟩,hs⟩⟩
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro p q h
    apply Subtype.ext
    apply archPairOf_injective
    exact congrArg (fun u : U => coefficientArch u.val) h
  · intro q
    have hq := q.property
    obtain ⟨p,ha,hb,hc,hp⟩ := coefficientArch_pair_exists a q.val hq.2.1.1.1
    have hq' := (archCut_pair_iff a p Z W ha hb).mp (hp ▸ hq.2.1)
    have he : pairCoefficients a p hc = q.val := coefficientArch_injective a ((coefficientArch_pair a p hc).trans hp)
    have ht : p ∈ T := by
      apply Finset.mem_filter.mpr
      refine ⟨(mem_rawPairs a Z p).mpr ⟨ha,hb,hq'.1,hc,hq'.2.1⟩,?_,hq'.2.2,hp ▸ hq.2.2⟩
      rw [rawResidueTuple,dite_eq_left hc,he]
      exact hq.1
    exact ⟨⟨p,ht⟩,Subtype.ext he⟩

def rawCylinderCount {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) : ℝ :=
  ∑ r ∈ cylinderTuples C, ((rawCylinderResidueSet C a r Z W s).card:ℝ)

theorem rawCylinderCount_card {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool) :
    rawCylinderCount C a Z W s =
      (((rawPairs a Z).filter fun p =>
        rawResidueTuple a S C.precision p ∈ cylinderTuples C ∧
        pairHeightAt a p*archDiscriminantRatio p < W ∧ archSigns (archPairOf p) = s).card:ℝ) := by
  let T := (rawPairs a Z).filter fun p =>
        rawResidueTuple a S C.precision p ∈ cylinderTuples C ∧
        pairHeightAt a p*archDiscriminantRatio p < W ∧ archSigns (archPairOf p) = s
  let U := cylinderTuples C
  let f := rawResidueTuple a S C.precision
  have hT : ∀ p ∈ T, f p ∈ U := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hf (r : CylinderTuple C) (hr : r ∈ U) :
      rawCylinderResidueSet C a r Z W s = T.filter (fun p => f p = r) := by
    ext p
    rw [rawCylinderResidueSet,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hp,he,hW,hs⟩
      have he' : f p = r := he
      have hr' : f p ∈ U := he'.symm ▸ hr
      exact ⟨⟨hp,hr',hW,hs⟩,he⟩
    · rintro ⟨⟨hp,_,hW,hs⟩,he⟩
      exact ⟨hp,he,hW,hs⟩
  change ∑ r ∈ U, _ = (T.card:ℝ)
  rw [Finset.sum_congr rfl (fun r hr => congrArg (fun n : ℕ => (n:ℝ)) (congrArg Finset.card (hf r hr))),
    ← Nat.cast_sum,← Finset.card_eq_sum_card_fiberwise hT]

end SelmerRank
