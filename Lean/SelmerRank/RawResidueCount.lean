import SelmerRank.ResidueLatticeCount
import SelmerRank.ArchVolumeNormalization

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawResidueTuple (a : IntegralContent K) (S : Finset (FinitePrime K)) (n : S → ℕ)
    (p : Pair K) : ∀ v : S, LocalResiduePair v.val (n v) :=
  if h : contentIdeal p ≤ (a.val:NFFractionalIdeal K) then
    coefficientResidueTuple a S n (pairCoefficients a p h) else fun _ => (0,0)

def rawResidueSet (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (i : LocalExponentList K)
    (r : SieveResidueTuple hC hS hP i) (Z W : ℝ) : Finset (Pair K) :=
  (rawPairs a Z).filter fun p =>
    rawResidueTuple a i.1 (sieveResiduePrecision hC hS hP i) p = r ∧
      pairHeightAt a p*archDiscriminantRatio p < W

theorem archCut_pair_iff (a : IntegralContent K) (p : Pair K) (Z W : ℝ)
    (hA : p.val.1 ≠ 0) (hB : p.val.2 ≠ 0) :
    archPairOf p ∈ archConductorCut ((excessNorm a)^12*Z) ((excessNorm a)^12*W) ↔
      inUnitRegion p ∧ pairHeightAt a p < Z ∧ pairHeightAt a p*archDiscriminantRatio p < W := by
  have hN := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) 12
  change (archRegular (archPairOf p) ∧ archUnitRegion (archPairOf p)) ∧
    archPairHeight (archPairOf p) < (excessNorm a)^12*Z ∧
    archPairHeight (archPairOf p)*archRatio (archPairOf p) < (excessNorm a)^12*W ↔ _
  rw [archUnitRegion_pair,iff_true_intro (archRegular_pair p hA hB),true_and,
    archPairHeight_pair,archRatio_pair]
  change _ ↔ inUnitRegion p ∧ archHeight p/(excessNorm a)^12 < Z ∧
    archHeight p/(excessNorm a)^12*archDiscriminantRatio p < W
  rw [div_lt_iff₀ hN,div_mul_eq_mul_div,
    div_lt_iff₀ hN,mul_comm Z,mul_comm W]

theorem rawResidueSet_card (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (i : LocalExponentList K)
    (r : SieveResidueTuple hC hS hP i) (Z W : ℝ) :
    (rawResidueSet hC hS hP a i r Z W).card =
      Nat.card (residueLatticeSet hC hS hP a i r ((excessNorm a)^12*Z) ((excessNorm a)^12*W)) := by
  let T := rawResidueSet hC hS hP a i r Z W
  let U := residueLatticeSet hC hS hP a i r ((excessNorm a)^12*Z) ((excessNorm a)^12*W)
  have hmem (p : T) := (mem_rawPairs a Z p.val).mp (Finset.mem_filter.mp p.property).1
  let f : T → U := fun p => ⟨pairCoefficients a p.val (hmem p).2.2.2.1,by
    obtain ⟨ha,hb,hr,hc,hz⟩ := hmem p
    obtain ⟨ht,hw⟩ := (Finset.mem_filter.mp p.property).2
    refine ⟨?_,?_⟩
    · rw [rawResidueTuple,dite_eq_left hc] at ht
      exact ht
    · rw [coefficientArch_pair]
      exact (archCut_pair_iff a p.val Z W ha hb).mpr ⟨hr,hz,hw⟩⟩
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro p q h
    apply Subtype.ext
    apply archPairOf_injective
    exact congrArg (fun u : U => coefficientArch u.val) h
  · intro q
    have hq := q.property
    obtain ⟨p,ha,hb,hc,hp⟩ := coefficientArch_pair_exists a q.val hq.2.1.1
    have hq' := (archCut_pair_iff a p Z W ha hb).mp (hp ▸ hq.2)
    have he : pairCoefficients a p hc = q.val := coefficientArch_injective a ((coefficientArch_pair a p hc).trans hp)
    have ht : p ∈ T := by
      apply Finset.mem_filter.mpr
      refine ⟨(mem_rawPairs a Z p).mpr ⟨ha,hb,hq'.1,hc,hq'.2.1⟩,?_,hq'.2.2⟩
      rw [rawResidueTuple,dite_eq_left hc,he]
      exact hq.1
    exact ⟨⟨p,ht⟩,Subtype.ext he⟩

def rawIndexCount (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (i : LocalExponentList K)
    (X Z : ℝ) : ℝ :=
  ∑ r ∈ sieveResidueTuples hC hS hP i,
    ((rawResidueSet hC hS hP a i r Z (X*excessNorm (signedPositiveIdeal i))).card:ℝ)

theorem rawIndexCount_card (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (i : LocalExponentList K)
    (X Z : ℝ) :
    rawIndexCount hC hS hP a i X Z =
      (((rawPairs a Z).filter fun p =>
        sieveIndexCompatible hC (pairClass p) (excessContent a p) i ∧
        pairHeightAt a p*archDiscriminantRatio p < X*excessNorm (signedPositiveIdeal i)).card:ℝ) := by
  let T := (rawPairs a Z).filter fun p =>
    sieveIndexCompatible hC (pairClass p) (excessContent a p) i ∧
    pairHeightAt a p*archDiscriminantRatio p < X*excessNorm (signedPositiveIdeal i)
  let U := sieveResidueTuples hC hS hP i
  let f := rawResidueTuple a i.1 (sieveResiduePrecision hC hS hP i)
  have hmem (p : Pair K) (hp : p ∈ rawPairs a Z) :
      f p ∈ U ↔ sieveIndexCompatible hC (pairClass p) (excessContent a p) i := by
    have hc := (mem_rawPairs a Z p).mp hp |>.2.2.2.1
    unfold f rawResidueTuple
    rw [dite_eq_left hc]
    exact sieveResidueTuples_compatible hC hS hP a _ p (excessContent_spec a p hc) hc i
  have hT : ∀ p ∈ T, f p ∈ U := fun p hp =>
    (hmem p (Finset.mem_filter.mp hp).1).mpr (Finset.mem_filter.mp hp).2.1
  have hf (r : SieveResidueTuple hC hS hP i) (hr : r ∈ U) :
      rawResidueSet hC hS hP a i r Z (X*excessNorm (signedPositiveIdeal i)) =
        T.filter (fun p => f p = r) := by
    ext p
    rw [rawResidueSet,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hp,he,hW⟩
      have he' : f p = r := he
      exact ⟨⟨hp,(hmem p hp).mp (he'.symm ▸ hr),hW⟩,he⟩
    · rintro ⟨⟨hp,_,hW⟩,he⟩
      exact ⟨hp,he,hW⟩
  change ∑ r ∈ U, _ = (T.card:ℝ)
  rw [Finset.sum_congr rfl (fun r hr => congrArg (fun n : ℕ => (n:ℝ)) (congrArg Finset.card (hf r hr))),
    ← Nat.cast_sum,← Finset.card_eq_sum_card_fiberwise hT]

end SelmerRank
