import SelmerRank.RawNegativeCount
import SelmerRank.RawAdditivePacking

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawOutsideGood_spec (hC : LocalConductorInput K) {S : Finset (FinitePrime K)}
    (C : LocalCylinderData S) (a : IntegralContent K) (Z W : ℝ) (s : RealPlaces K → Bool)
    (p : Pair K) (hp : p ∈ rawOutsideGoodSet hC C a Z W s)
    (hgood : ∀ v : S, C.region v ⊆ localGoodPair v.val) :
    excessContent a p = 1 ∧ ∀ v : FinitePrime K, v ∉ S → quotientExponent hC (pairClass p) v = 0 := by
  obtain ⟨hp',hbad⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp'',ht,_,_⟩ := Finset.mem_filter.mp hp'
  have hc := (mem_rawPairs a Z p).mp hp'' |>.2.2.2.1
  have h := excessContent_spec a p hc
  have ht' := (rawCylinder_test C a p hc).mp ht
  have hzero (v : FinitePrime K) : contentAt (excessContent a p) v = 0 := by
    by_cases hv : v ∈ S
    · have hg := hgood ⟨v,hv⟩ (ht' ⟨v,hv⟩)
      have hh := (integralLocalPair_primitive_iff v (normalizedAt a v p) _).mp hg.1
      rwa [excess_content_order a (excessContent a p) p v h] at hh
    · have hb : v ∉ sieveBad hC (pairClass p) (excessContent a p) := fun h => hv (hbad h)
      exact (not_not.mp (fun hh => hb ((mem_sieveBad _ _ _ _).mpr hh))).1
  refine ⟨(sievePositive_eq_bad_iff hC (pairClass p) _).mp ?_,?_⟩
  · ext v
    simp [hzero v]
  · intro v hv
    have hb : v ∉ sieveBad hC (pairClass p) (excessContent a p) := fun h => hv (hbad h)
    exact (not_not.mp (fun hh => hb ((mem_sieveBad _ _ _ _).mpr hh))).2

theorem prescribedLocalPair_record (hC : LocalConductorInput K) (a c : IntegralContent K)
    (p : Pair K) (v : FinitePrime K) (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K))
    (hc : c = 1) (S : Finset (FinitePrime K)) :
    localRecordAt hC S v (prescribedLocalPair a c p v h) = localRecord hC S (classFiniteData (pairClass p)) v := by
  have hp : contentOrder v (normalizedAt a v p) = 0 := by
    rw [excess_content_order a c p v h,hc,contentAt]
    simp [FractionalIdeal.count_one]
  unfold prescribedLocalPair localRecordAt
  rw [localDiscConductorData_representative hC v _ hp,normalizedAt_class,classRecord_eq]
  have he : 2 ≤ (primitiveDisc v (pairClass p)).toNat ↔ 2 ≤ primitiveDisc v (pairClass p) := by omega
  simp only [he]

theorem rawCellFinite_spec {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1)
    (hI : i.1.1 ⊆ S) (a : IntegralContent K) (Z W : ℝ) (p : Pair K)
    (hp : p ∈ rawOutsideGoodSet hC (cellCylinder R H hR Γ i S) a Z W i.2.2.1) :
    excessContent a p = 1 ∧
      (∀ v : FinitePrime K, quotientExponent hC (pairClass p) v = recordQuotient i.1 v) ∧
      (∀ v ∈ S, localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) v = recordValue i.1 v) ∧
      classRamifiedRecord R H Γ (pairClass p) = i.2.1 := by
  let C := cellCylinder R H hR Γ i S
  obtain ⟨hc,hq⟩ := rawOutsideGood_spec hC C a Z W i.2.2.1 p hp (fun _ _ h => h.1)
  obtain ⟨hp',_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp'',ht,_,_⟩ := Finset.mem_filter.mp hp'
  have hpC := (mem_rawPairs a Z p).mp hp'' |>.2.2.2.1
  have hh := excessContent_spec a p hpC
  have htest := (rawCylinder_test C a p hpC).mp ht
  refine ⟨hc,?_,?_,?_⟩
  · intro v
    by_cases hv : v ∈ S
    · exact ((prescribedLocalPair_stratum hC a _ p v hh _).mp
        (cellLocalEvent_quotient R H Γ i.1 i.2.1 v _ (htest ⟨v,hv⟩) hS)).2
    · rw [hq v hv,recordQuotient,dite_eq_right (fun h => hv (hI h))]
  · intro v hv
    have he := (htest ⟨v,hv⟩).2.1
    rwa [prescribedLocalPair_record hC a _ p v hh hc] at he
  · funext d v
    have hv' : v.val ∈ S := hI (hS (ramified_subset_twistSpecialPrimes H Γ d v.property))
    have he := (htest ⟨v.val,hv'⟩).2.2 d v.property
    rw [prescribedLocalPair_rootDatum R H a _ p v.val _ hh] at he
    exact he

def recordQuotientNorm (r : DiscConductorRecord K) : ℝ :=
  ∏ v ∈ r.1, primeNorm v^(recordQuotient r v)

theorem recordQuotientNorm_pos (r : DiscConductorRecord K) : 0 < recordQuotientNorm r :=
  Finset.prod_pos fun v _ => pow_pos (primeNorm_pos v) _

theorem recordQuotientNorm_class (hC : LocalConductorInput K) (r : DiscConductorRecord K)
    (E : IsoClass K) (hr : ∀ v, quotientExponent hC E v = recordQuotient r v) :
    ((conductorQuotientIdeal hC E).absNorm:ℝ) = recordQuotientNorm r := by
  rw [conductorQuotientIdeal,idealOfOrders_norm _ (quotientExponent_cofinite hC E),
    orderProduct_eq_prod _ r.1 (by intro v hv; rw [hr,recordQuotient,dite_eq_right hv]; simp)]
  unfold recordQuotientNorm
  simp_rw [hr,zpow_natCast]

theorem rawCellFinite_disc_cut {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1)
    (hI : i.1.1 ⊆ S) (a : IntegralContent K) (Z W : ℝ) (p : Pair K)
    (hp : p ∈ rawOutsideGoodSet hC (cellCylinder R H hR Γ i S) a Z W i.2.2.1) :
    pairHeightAt a p*archDiscriminantRatio p = ((actualConductorData hC).candidateNorm (pairClass p):ℝ)*recordQuotientNorm i.1 := by
  obtain ⟨hc,hq,_,_⟩ := rawCellFinite_spec R H hR Γ i S hS hI a Z W p hp
  have hC' := (mem_rawPairs a Z p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1 |>.2.2.2.1
  have h := pairHeightAt_eq a (excessContent a p) p (excessContent_spec a p hC')
  rw [hc] at h
  simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at h
  rw [h,← classArchRatio_eq]
  change correctedHeight (pairClass p)*classArchRatio (pairClass p) = _
  rw [← conductor_height_identity hC (pairClass p),recordQuotientNorm_class hC _ _ hq]

end SelmerRank
