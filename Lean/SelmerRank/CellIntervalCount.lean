import SelmerRank.LargeRecordTail
import SelmerRank.FixedCylinderLimit
import SelmerRank.RadialInterval
import SelmerRank.UnweightedCentralCount

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawOutsideGood_mono_width (hC : LocalConductorInput K) {S : Finset (FinitePrime K)}
    (C : LocalCylinderData S) (a : IntegralContent K) (Z W₁ W₂ : ℝ) (s : RealPlaces K → Bool)
    (hW : W₁ ≤ W₂) :
    rawOutsideGoodSet hC C a Z W₁ s ⊆ rawOutsideGoodSet hC C a Z W₂ s := by
  intro p hp
  obtain ⟨hp',hb⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,ht,hw,hs⟩ := Finset.mem_filter.mp hp'
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,ht,hw.trans_le hW,hs⟩,hb⟩

def rawCellInterval {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (a : IntegralContent K) (L l u X : ℝ) : Finset (Pair K) :=
  rawOutsideGoodSet hC (cellCylinder R H hR Γ i S) a (L*X) ((u*recordQuotientNorm i.1)*X) i.2.2.1 \
    rawOutsideGoodSet hC (cellCylinder R H hR Γ i S) a (L*X) ((l*recordQuotientNorm i.1)*X) i.2.2.1

theorem rawCellInterval_limit {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) (a : IntegralContent K)
    (L l u : ℝ) (hL : 0 < L) (hlu : l ≤ u) :
    Tendsto (fun X : ℝ => ((rawCellInterval R H hR Γ i S a L l u X).card:ℝ)/X^(5/6:ℝ)) atTop
      (𝓝 (fixedCylinderMass hC (cellCylinder R H hR Γ i S) *
        (volume.real (archSignedCut L (u*recordQuotientNorm i.1) i.2.2.1) -
         volume.real (archSignedCut L (l*recordQuotientNorm i.1) i.2.2.1))/baseCovolume K)) := by
  let C := cellCylinder R H hR Γ i S
  let hSt := localRootStability_conductor R hR
  have h₁ := fixedCylinder_limit hBW hA hC hSt C hS a i.2.2.1 L (u*recordQuotientNorm i.1) hL
  have h₂ := fixedCylinder_limit hBW hA hC hSt C hS a i.2.2.1 L (l*recordQuotientNorm i.1) hL
  have ht := h₁.sub h₂
  have he : fixedCylinderMass hC C*volume.real (archSignedCut L (u*recordQuotientNorm i.1) i.2.2.1)/baseCovolume K -
      fixedCylinderMass hC C*volume.real (archSignedCut L (l*recordQuotientNorm i.1) i.2.2.1)/baseCovolume K =
      fixedCylinderMass hC C*(volume.real (archSignedCut L (u*recordQuotientNorm i.1) i.2.2.1) -
      volume.real (archSignedCut L (l*recordQuotientNorm i.1) i.2.2.1))/baseCovolume K := by ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  have hsub := rawOutsideGood_mono_width hC C a (L*X) ((l*recordQuotientNorm i.1)*X)
    ((u*recordQuotientNorm i.1)*X) i.2.2.1 (by gcongr; exact (recordQuotientNorm_pos i.1).le)
  rw [rawCellInterval,Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub),sub_div]

theorem rawCellInterval_spec {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1)
    (hI : i.1.1 ⊆ S) (a : IntegralContent K) (L l u X : ℝ) (hX : 0 < X) (p : Pair K)
    (hp : p ∈ rawCellInterval R H hR Γ i S a L l u X) :
    ((actualConductorData hC).candidateNorm (pairClass p):ℝ)/X ∈ Ico l u := by
  let C := cellCylinder R H hR Γ i S
  obtain ⟨hp',hn⟩ := Finset.mem_sdiff.mp hp
  have he := rawCellFinite_disc_cut R H hR Γ i S hS hI a (L*X) ((u*recordQuotientNorm i.1)*X) p hp'
  obtain ⟨hp0,hb⟩ := Finset.mem_filter.mp hp'
  obtain ⟨hp'',ht,hu,hs⟩ := Finset.mem_filter.mp hp0
  have hl : (l*recordQuotientNorm i.1)*X ≤ pairHeightAt a p*archDiscriminantRatio p := by
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp'',ht,h,hs⟩,hb⟩)
  rw [he] at hl hu
  have hD := recordQuotientNorm_pos i.1
  refine ⟨(le_div_iff₀ hX).mpr ?_,(div_lt_iff₀ hX).mpr ?_⟩
  · apply (mul_le_mul_iff_left₀ hD).mp
    simpa only [mul_comm _ (recordQuotientNorm i.1),mul_assoc] using hl
  · apply (mul_lt_mul_iff_left₀ hD).mp
    simpa only [mul_comm _ (recordQuotientNorm i.1),mul_assoc] using hu

def rawCellRecordSet {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (a : IntegralContent K) (L l u X : ℝ) : Finset (Pair K) :=
  (rawCellInterval R H hR Γ i S a L l u X).filter fun p =>
    recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p))

theorem rawCellRecordSet_tail {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (a : IntegralContent K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : Finset (FinitePrime K)) (L l u X : ℝ), 0 < L → 0 < X →
      twistSpecialPrimes H Γ ⊆ i.1.1 → i.1.1 ⊆ S → contentSupport a ⊆ S →
      ((rawCellInterval R H hR Γ i S a L l u X).card:ℝ) -
        (rawCellRecordSet R H hR Γ i S a L l u X).card ≤ B*(L*X)^(5/6:ℝ)*primeSquareTail S := by
  obtain ⟨B,hB,hbound⟩ := rawPrimeDivisible_union_bound a
  refine ⟨B,hB,?_⟩
  intro S L l u X hL hX hS hI ha
  let T := rawCellInterval R H hR Γ i S a L l u X
  let U := rawCellRecordSet R H hR Γ i S a L l u X
  let J := (T.biUnion fun p => (classRecord_finite hC (twistSpecialPrimes H Γ) (pairClass p)).toFinset) \ S
  have hJ : Disjoint S J := Finset.disjoint_sdiff
  have hsub : T \ U ⊆ J.biUnion (fun v => rawPrimeDivisible a (L*X) v) := by
    intro p hp
    obtain ⟨hpT,hpU⟩ := Finset.mem_sdiff.mp hp
    have hp' := (Finset.mem_sdiff.mp hpT).1
    have hneq : recordValue i.1 ≠ localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) :=
      fun he => hpU (Finset.mem_filter.mpr ⟨hpT,he⟩)
    obtain ⟨v,hv⟩ : ∃ v, recordValue i.1 v ≠ localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) v := by
      by_contra! h
      exact hneq (funext h)
    have hvs : v ∉ S := fun h => hv ((rawCellFinite_spec R H hR Γ i S hS hI a (L*X) ((u*recordQuotientNorm i.1)*X) p hp').2.2.1 v h).symm
    have hbad : localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) v ≠ none := by
      have hn : v ∉ i.1.1 := fun h => hvs (hI h)
      intro h
      exact hv (by simp [recordValue,hn,h])
    refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hpT,?_,⟩,hvs⟩,?_⟩
    · exact (classRecord_finite hC (twistSpecialPrimes H Γ) (pairClass p)).mem_toFinset.mpr hbad
    · exact rawCell_missing_record_additive R H hR Γ i S hS hI a ha (L*X) _ p hp' v hvs hbad
  have hU : U ⊆ T := Finset.filter_subset _ _
  have hcard : (T.card:ℝ)-U.card = ((T\U).card:ℝ) := by
    rw [Finset.card_sdiff_of_subset hU,Nat.cast_sub (Finset.card_le_card hU)]
  rw [hcard]
  calc
    _ ≤ ((J.biUnion fun v => rawPrimeDivisible a (L*X) v).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ B*(L*X)^(5/6:ℝ)*∑ v ∈ J, 1/primeNorm v^2 := hbound (L*X) J (mul_pos hL hX)
    _ ≤ _ := mul_le_mul_of_nonneg_left (primeSquareTail_bound S J hJ) (by positivity)

end SelmerRank
