import SelmerRank.DiscSquareVolume
import SelmerRank.CellMassNormalization

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter WeierstrassCurve
open scoped NumberField Classical ENNReal nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawDiscSquare_compl_good (v : FinitePrime K)
    (p : LocalIntegers v × LocalIntegers v) (hp : p ∉ rawDiscTail v 2) :
    p ∈ localGoodPair v := by
  refine ⟨?_,?_⟩
  · by_contra hn
    have hn' : p.1 ∈ localResidueIdeal v 4 ∧ p.2 ∈ localResidueIdeal v 6 := by
      simpa only [localPrimitive,not_or,not_not] using hn
    apply hp
    change -16*(4*p.1^3+27*p.2^2) ∈ localResidueIdeal v 2
    let I := localResidueIdeal v 2
    exact I.mul_mem_left _ (I.add_mem
      (I.mul_mem_left _ (I.pow_mem_of_mem (localResidueIdeal_mono v (by decide) hn'.1) 3 (by decide)))
      (I.mul_mem_left _ (I.pow_mem_of_mem (localResidueIdeal_mono v (by decide) hn'.2) 2 (by decide))))
  · intro hn
    exact hp (by simp [rawDiscTail,localDiscriminant,hn])

theorem cellLocalEvent_outside {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hS : twistSpecialPrimes H Γ ⊆ i.1.1) (v : FinitePrime K) (hv : v ∉ i.1.1) :
    cellLocalEvent R H Γ i.1 i.2.1 v = (rawDiscTail v 2)ᶜ := by
  have hs : v ∉ twistSpecialPrimes H Γ := fun h => hv (hS h)
  ext p
  change (p ∈ localGoodPair v ∧ localRecordAt hC (twistSpecialPrimes H Γ) v p = recordValue i.1 v ∧ _) ↔ p ∉ rawDiscTail v 2
  constructor
  · rintro ⟨hg,hr,_⟩
    have hl : ¬ 2 ≤ localNatOrder v (localDiscriminant v p) := by
      intro hl
      simp [localRecordAt,localDiscConductorData,recordValue,hv,hl] at hr
    simpa [rawDiscTail,localResidueIdeal_iff,localDisc_nonzero v p hg.2] using hl
  · intro hp
    have hg := rawDiscSquare_compl_good v p hp
    have hl : ¬ 2 ≤ localNatOrder v (localDiscriminant v p) := by
      simpa [rawDiscTail,localResidueIdeal_iff,localDisc_nonzero v p hg.2] using hp
    refine ⟨hg,?_,?_⟩
    · simp [localRecordAt,localDiscConductorData,recordValue,hv,hs,hl]
    · intro d hd
      exact False.elim (hs (ramified_subset_twistSpecialPrimes H Γ d hd))

theorem prescribedLocalPair_good_iff (a c : IntegralContent K) (p : Pair K)
    (v : FinitePrime K)
    (h : contentIdeal p = (a.val : NFFractionalIdeal K)*(c.val : NFFractionalIdeal K)) :
    prescribedLocalPair a c p v h ∈ localGoodPair v ↔ contentAt c v = 0 := by
  unfold localGoodPair prescribedLocalPair
  rw [mem_ofPred_eq,integralLocalPair_primitive_iff,excess_content_order a c p v h]
  simp only [integralLocalPair_nonsingular,ne_eq,not_false_eq_true,and_true]

theorem rawSquareFreeOutside_cell_spec {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1) (hI : i.1.1 ⊆ S)
    (a : IntegralContent K) (ha : contentSupport a ⊆ S) (Z W : ℝ) (p : Pair K) :
    p ∈ rawSquareFreeOutside (cellCylinder R H hR Γ i S) a Z W i.2.2.1 ↔
      p ∈ rawPairs a Z ∧ contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      classArchSigns (pairClass p) = i.2.2.1 ∧
      recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) ∧
      classRamifiedRecord R H Γ (pairClass p) = i.2.1 ∧
      pairHeightAt a p*archDiscriminantRatio p < W := by
  let C := cellCylinder R H hR Γ i S
  constructor
  · intro hp
    obtain ⟨hp',hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,ht,hW,hsig⟩ := Finset.mem_filter.mp hp'
    have hpC := ((mem_rawPairs a Z p).mp hpR).2.2.2.1
    have hc := excessContent_spec a p hpC
    have ht' := (rawCylinder_test C a p hpC).mp ht
    have hout (v : FinitePrime K) (hv : v ∉ S) :
        prescribedLocalPair a (excessContent a p) p v hc ∈ cellLocalEvent R H Γ i.1 i.2.1 v := by
      rw [cellLocalEvent_outside R H Γ i hS v (fun h => hv (hI h)),mem_compl_iff,prescribedLocalPair_discTail,
        contentAt_zero_of_not_mem a v (fun h => hv (ha h)),mul_zero,sub_zero]
      intro h
      exact hv (hbad ((rawRecordedPrimes_mem p v).mpr (by omega)))
    have hall (v : FinitePrime K) :
        prescribedLocalPair a (excessContent a p) p v hc ∈ cellLocalEvent R H Γ i.1 i.2.1 v := by
      by_cases hv : v ∈ S
      · exact ht' ⟨v,hv⟩
      · exact hout v hv
    have hz (v : FinitePrime K) : contentAt (excessContent a p) v = 0 :=
      (prescribedLocalPair_good_iff a _ p v hc).mp (hall v).1
    have h1 : excessContent a p = 1 := by
      apply Subtype.ext
      apply FractionalIdeal.coeIdeal_injective' (S := (𝓞 K)⁰) (P := K) le_rfl
      change ((excessContent a p).val : NFFractionalIdeal K) = ((1:Ideal (𝓞 K)):NFFractionalIdeal K)
      rw [show ((1:Ideal (𝓞 K)):NFFractionalIdeal K) = 1 from (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K).map_one]
      apply fractionalIdeal_eq_of_counts (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero (excessContent a p).property)) one_ne_zero
      intro v
      rw [FractionalIdeal.count_one]
      exact hz v
    refine ⟨hpR,(excessContent_one_iff a p hpC).mp h1,(classArchSigns_eq p).trans hsig,?_,?_,hW⟩
    · funext v
      exact ((prescribedLocalPair_record hC a _ p v hc h1 _).symm.trans (hall v).2.1).symm
    · funext d v
      have he := (hall v.val).2.2 d v.property
      rw [prescribedLocalPair_rootDatum R H a _ p v.val _ hc] at he
      exact he
  · rintro ⟨hpR,hco,hsig,hrec,hram,hW⟩
    have hpC := ((mem_rawPairs a Z p).mp hpR).2.2.2.1
    have hc := excessContent_spec a p hpC
    have h1 := (excessContent_one_iff a p hpC).mpr hco
    have hall (v : FinitePrime K) :
        prescribedLocalPair a (excessContent a p) p v hc ∈ cellLocalEvent R H Γ i.1 i.2.1 v := by
      refine ⟨(prescribedLocalPair_good_iff a _ p v hc).mpr ?_,?_,?_⟩
      · rw [h1,contentAt]
        simp [FractionalIdeal.count_one]
      · rw [prescribedLocalPair_record hC a _ p v hc h1]
        exact (congrFun hrec v).symm
      · intro d hv
        rw [prescribedLocalPair_rootDatum R H a _ p v _ hc]
        exact congrFun (congrFun hram d) ⟨v,hv⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpR,?_,hW,(classArchSigns_eq p).symm.trans hsig⟩,?_⟩
    · exact (rawCylinder_test C a p hpC).mpr fun v => hall v.val
    · intro v hv
      by_contra hn
      have ht := hall v
      rw [cellLocalEvent_outside R H Γ i hS v (fun h => hn (hI h)),mem_compl_iff,prescribedLocalPair_discTail,
        contentAt_zero_of_not_mem a v (fun h => hn (ha h)),mul_zero,sub_zero] at ht
      exact ht (by have h := (rawRecordedPrimes_mem p v).mp hv; omega)

end SelmerRank
