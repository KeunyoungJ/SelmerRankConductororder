import SelmerRank.ExactCellCylinder
import SelmerRank.PairShellVolume

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical ENNReal nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cellUnweightedMass_squareFree {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1) (hI : i.1.1 ⊆ S) :
    cellUnweightedMass R H Γ i =
      (∏' v : FinitePrime K, (1-discSquareMass S v))*cylinderMass (cellCylinder R H hR Γ i S) := by
  let f : FinitePrime K → ℝ≥0∞ := fun v => localPairHaar v (cellLocalEvent R H Γ i.1 i.2.1 v)
  let g : FinitePrime K → ℝ≥0∞ := fun v => if v ∈ S then f v else 1
  let h : FinitePrime K → ℝ≥0∞ := fun v => if v ∈ S then 1 else f v
  have hf : ∀ v, f v ≤ 1 := fun _ => MeasureTheory.prob_le_one
  have hg : ∀ v, g v ≤ 1 := by intro v; by_cases hv : v ∈ S <;> simp [g,hv,hf]
  have hh : ∀ v, h v ≤ 1 := by intro v; by_cases hv : v ∈ S <;> simp [h,hv,hf]
  have hprod := (probabilityProduct_hasProd_real h hh).mul (probabilityProduct_hasProd_real g hg)
  have he : (fun v => (h v).toReal*(g v).toReal) = fun v => (f v).toReal := by
    funext v
    by_cases hv : v ∈ S <;> simp [g,h,hv]
  rw [he] at hprod
  have hg' : (∏' v,g v).toReal = cylinderMass (cellCylinder R H hR Γ i S) := by
    have hgprod : HasProd (fun v => (g v).toReal) (∏ v ∈ S, (f v).toReal) := by
      have hp := hasProd_prod_of_ne_finset_one (L:=SummationFilter.unconditional _) (s:=S) (f:=fun v => (g v).toReal)
        (by intro v hv; simp [g,hv])
      convert hp using 1
      apply Finset.prod_congr rfl
      intro v hv
      simp [g,hv]
    rw [(probabilityProduct_hasProd_real g hg).unique hgprod]
    unfold cylinderMass
    change ∏ v ∈ S, (f v).toReal = ∏ v ∈ S.attach, (f v.val).toReal
    rw [Finset.prod_attach S (fun v => (f v).toReal)]
  have hh' : (∏' v,h v).toReal = ∏' v : FinitePrime K, (1-discSquareMass S v) := by
    rw [← (probabilityProduct_hasProd_real h hh).tprod_eq]
    apply tprod_congr
    intro v
    by_cases hv : v ∈ S
    · simp [h,discSquareMass,hv]
    · simp only [h,hv,ite_false,discSquareMass,f,← Measure.real_def,cellLocalEvent_outside R H Γ i hS v (fun hv' => hv (hI hv'))]
      rw [measureReal_compl (rawDiscTail_measurable v 2),probReal_univ]
  change (∏' v,f v).toReal = _
  rw [(probabilityProduct_hasProd_real f hf).unique hprod,hh',hg']

theorem actualCell_special_subset {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) {X : ℝ} {E : IsoClass K}
    (he : actualCellInside R H Γ i X E) : twistSpecialPrimes H Γ ⊆ i.1.1 := by
  intro v hv
  apply (recordValue_support i.1 v).mp
  rw [he.2.2.2.2.1,classRecord_eq,ite_eq_left (Or.inl hv)]
  simp

theorem actualCell_quotient {hC : LocalConductorInput K} (_R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (E : IsoClass K)
    (hrec : recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData E)) :
    ∀ v, quotientExponent hC E v = recordQuotient i.1 v := by
  intro v
  have hv := congrFun hrec v
  by_cases hm : v ∈ i.1.1
  · rw [recordValue,dite_eq_left hm,classRecord_eq] at hv
    split at hv
    · have hval := Option.some.inj hv
      have hl := congrArg Prod.fst hval
      have hf := congrArg Prod.snd hval
      rw [recordQuotient,dite_eq_left hm]
      have hq := quotientExponent_eq hC E v
      have hn := primitiveDisc_nonneg v E
      have hle := actualConductor_le_primitiveDisc hC E v
      omega
    · contradiction
  · rw [recordValue,dite_eq_right hm] at hv
    rw [missingRecord_zero_quotient hC _ (wild_subset_twistSpecialPrimes H Γ) E v hv.symm,
      recordQuotient,dite_eq_right hm]

theorem rawCell_exact_interval {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1) (hI : i.1.1 ⊆ S)
    (a : IntegralContent K) (ha : contentSupport a ⊆ S)
    (X Z l u : ℝ) (hX : 0 < X) (hu : u ≤ 1)
    (he : radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 = Ico l u) :
    (exactRawSample hC a X Z).filter (fun p => actualCellInside R H Γ i X (pairClass p)) =
      rawSquareFreeOutside (cellCylinder R H hR Γ i S) a Z (u*(X*recordQuotientNorm i.1)) i.2.2.1 \
        rawSquareFreeOutside (cellCylinder R H hR Γ i S) a Z (l*(X*recordQuotientNorm i.1)) i.2.2.1 := by
  have hD := recordQuotientNorm_pos i.1
  have hdisc (p : Pair K) (hc : contentIdeal p = (a.val : NFFractionalIdeal K))
      (hr : recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p))) :
      pairHeightAt a p*archDiscriminantRatio p =
      ((actualConductorData hC).candidateNorm (pairClass p):ℝ)*recordQuotientNorm i.1 := by
    have hH := pairHeightAt_eq a 1 p (by simpa using hc)
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at hH
    rw [hH,← classArchRatio_eq]
    change correctedHeight (pairClass p)*classArchRatio (pairClass p) = _
    rw [← conductor_height_identity hC _,recordQuotientNorm_class hC _ _ (actualCell_quotient R H Γ i _ hr)]
  have hrad (p : Pair K) (hc : contentIdeal p = (a.val : NFFractionalIdeal K))
      (hr : recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p))) :
      ((actualConductorData hC).candidateNorm (pairClass p):ℝ)/X ∈ Ico l u ↔
      l*(X*recordQuotientNorm i.1) ≤ pairHeightAt a p*archDiscriminantRatio p ∧
        pairHeightAt a p*archDiscriminantRatio p < u*(X*recordQuotientNorm i.1) := by
    rw [hdisc p hc hr,mem_Ico,le_div_iff₀ hX,div_lt_iff₀ hX,← mul_assoc,← mul_assoc,
      mul_le_mul_iff_left₀ hD,mul_lt_mul_iff_left₀ hD]
  ext p
  rw [Finset.mem_filter,Finset.mem_sdiff,
    rawSquareFreeOutside_cell_spec R H hR Γ i S hS hI a ha,
    rawSquareFreeOutside_cell_spec R H hR Γ i S hS hI a ha]
  constructor
  · rintro ⟨hp,hc⟩
    obtain ⟨hpR,hco,hN⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,_,hs,hrad',hr,hb⟩ := hc
    rw [he,hrad p hco hr] at hrad'
    exact ⟨⟨hpR,hco,hs,hr,hb,hrad'.2⟩,fun h => (not_lt_of_ge hrad'.1) h.2.2.2.2.2⟩
  · rintro ⟨⟨hpR,hco,hs,hr,hb,hw⟩,hn⟩
    have hl : l*(X*recordQuotientNorm i.1) ≤ pairHeightAt a p*archDiscriminantRatio p := by
      by_contra! hh
      exact hn ⟨hpR,hco,hs,hr,hb,hh⟩
    have hrad' := (hrad p hco hr).mpr ⟨hl,hw⟩
    have hN := (div_lt_one hX).mp (hrad'.2.trans_le hu)
    have hp' := (mem_rawPairs a Z p).mp hpR
    exact ⟨Finset.mem_filter.mpr ⟨hpR,hco,hN⟩,hX,pair_regular p hp'.1 hp'.2.1,hs,he.symm ▸ hrad',hr,hb⟩


def cellRadialEndpoints (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) : ℝ × ℝ :=
  let h := radialRecordEvent_interval H Γ i.2.1 i.2.2.2.1 i.2.2.2.2
  (h.choose,h.choose_spec.choose)

theorem cellRadialEndpoints_spec (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    let e := cellRadialEndpoints H Γ i
    0 < e.1 ∧ 0 < e.2 ∧ e.2 ≤ 1 ∧
      radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 = Ico e.1 e.2 :=
  (radialRecordEvent_interval H Γ i.2.1 i.2.2.2.1 i.2.2.2.2).choose_spec.choose_spec

def cellPairVolume {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (X Z : ℝ) : ℝ :=
  let e := cellRadialEndpoints H Γ i
  if twistSpecialPrimes H Γ ⊆ i.1.1 ∧ e.1 ≤ e.2 then
    cellUnweightedMass R H Γ i *
      (volume.real (archSignedCut Z (e.2*(X*recordQuotientNorm i.1)) i.2.2.1) -
       volume.real (archSignedCut Z (e.1*(X*recordQuotientNorm i.1)) i.2.2.1))/baseCovolume K
  else 0

theorem rawSquareFreeOutside_mono_width {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (Z W₁ W₂ : ℝ) (s : RealPlaces K → Bool) (hW : W₁ ≤ W₂) :
    rawSquareFreeOutside C a Z W₁ s ⊆ rawSquareFreeOutside C a Z W₂ s := by
  intro p hp
  obtain ⟨hp',hb⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpR,ht,hw,hs⟩ := Finset.mem_filter.mp hp'
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpR,ht,hw.trans_le hW,hs⟩,hb⟩

theorem exactRawCell_uniform_volume {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K) (a : IntegralContent K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 1 ≤ Z →
      |(∑ p ∈ exactRawSample hC a X Z, ind (actualCellInside R H Γ i X (pairClass p))) -
        cellPairVolume R H Γ i X Z| ≤ B*Z^(5/6-sieveEta K/104) := by
  let e := cellRadialEndpoints H Γ i
  obtain ⟨hl,hu,hu',he⟩ := cellRadialEndpoints_spec H Γ i
  by_cases hv : twistSpecialPrimes H Γ ⊆ i.1.1 ∧ e.1 ≤ e.2
  · let S := i.1.1 ∪ (wildPlaces K ∪ contentSupport a)
    let C := cellCylinder R H hR Γ i S
    have hS : wildPlaces K ∪ contentSupport a ⊆ S := Finset.subset_union_right
    have hI : i.1.1 ⊆ S := Finset.subset_union_left
    have ha : contentSupport a ⊆ S := fun _ hv => hS (Finset.mem_union_right _ hv)
    obtain ⟨B,hB,hcount⟩ := rawSquareFreeOutside_estimate hBW hA hC a S hS C i.2.2.1
    refine ⟨2*B,by positivity,?_⟩
    intro X Z hX hZ
    let W := fun t => t*(X*recordQuotientNorm i.1)
    let T := fun t => rawSquareFreeOutside C a Z (W t) i.2.2.1
    have hs : (∑ p ∈ exactRawSample hC a X Z, ind (actualCellInside R H Γ i X (pairClass p))) =
        ((T e.2).card:ℝ)-(T e.1).card := by
      unfold ind
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
        rawCell_exact_interval R H hR Γ i S hv.1 hI a ha X Z e.1 e.2 hX hu' he]
      have hsub : T e.1 ⊆ T e.2 :=
        rawSquareFreeOutside_mono_width C a Z _ _ i.2.2.1
          (mul_le_mul_of_nonneg_right hv.2 (mul_nonneg hX.le (recordQuotientNorm_pos i.1).le))
      change ((T e.2 \ T e.1).card:ℝ) = _
      rw [Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub)]
    have hmass := cellUnweightedMass_squareFree R H hR Γ i S hv.1 hI
    have hvol : cellPairVolume R H Γ i X Z =
        squareFreeVolume C Z (W e.2) i.2.2.1 - squareFreeVolume C Z (W e.1) i.2.2.1 := by
      unfold cellPairVolume squareFreeVolume
      dsimp only
      rw [ite_eq_left hv,hmass]
      dsimp [C,W,e]
      ring
    rw [hs,hvol]
    rw [show ((T e.2).card:ℝ)-(T e.1).card -
      (squareFreeVolume C Z (W e.2) i.2.2.1-squareFreeVolume C Z (W e.1) i.2.2.1) =
      (((T e.2).card:ℝ)-squareFreeVolume C Z (W e.2) i.2.2.1) -
      (((T e.1).card:ℝ)-squareFreeVolume C Z (W e.1) i.2.2.1) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hcount Z (W e.2) hZ) (hcount Z (W e.1) hZ)).trans_eq (by ring))
  · refine ⟨0,le_rfl,?_⟩
    intro X Z hX hZ
    have hzero (p : Pair K) : ¬ actualCellInside R H Γ i X (pairClass p) := by
      intro hp
      apply hv
      refine ⟨actualCell_special_subset R H Γ i hp,?_⟩
      have hr := hp.2.2.2.1
      rw [he] at hr
      exact hr.1.trans hr.2.le
    simp only [ind,hzero,ite_false,Finset.sum_const_zero,cellPairVolume,show ¬ (twistSpecialPrimes H Γ ⊆ i.1.1 ∧ (cellRadialEndpoints H Γ i).1 ≤ (cellRadialEndpoints H Γ i).2) from hv,
      ite_false,sub_self,abs_zero,zero_mul,le_refl]

theorem cellPairShell_approx {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K) (h : FiniteCutoffs (rootFamily R)) :
    ShellApprox (shellSum (rootFamily R) h (fun X E => ind (actualCellInside R H Γ i X E)))
      (pairShellVolume (cellPairVolume R H Γ i) K) := by
  apply shellApprox_of_raw hC (rootNegative R) h _ _ (b:=5/6-sieveEta K/104)
  · linarith [sieveEta_le (K:=K)]
  · linarith [sieveEta_pos (K:=K)]
  · intro c
    exact exactRawCell_uniform_volume R H hR Γ i hBW hA (chosenContent c)

end SelmerRank
