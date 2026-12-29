import SelmerRank.CellIntervalCount
import SelmerRank.CellRadialMass

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def actualClassCellSample {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (h : FiniteCutoffs (rootFamily R)) (c : ClassGroup (𝓞 K)) (X : ℝ) : Finset (IsoClass K) :=
  (sample (rootFamily R) h X).filter fun E => actualCellInside R H Γ i X E ∧ classContent E = c

theorem rawCellRecordSet_class_bound {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (h : FiniteCutoffs (rootFamily R)) (c : ClassGroup (𝓞 K))
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1) (hI : i.1.1 ⊆ S)
    (L l u X : ℝ) (hX : 0 < X) (hu : u ≤ 1)
    (he : radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 = Ico l u) :
    2*(rawCellRecordSet R H hR Γ i S (chosenContent c) L l u X).card ≤
      Units.torsionOrder K*(actualClassCellSample R H Γ i h c X).card := by
  let a := chosenContent c
  let T := rawCellRecordSet R H hR Γ i S a L l u X
  let U := actualClassCellSample R H Γ i h c X
  have hT (p : Pair K) (hp : p ∈ T) :
      p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧ contentIdeal p = (a.val:NFFractionalIdeal K) ∧ pairClass p ∈ U := by
    obtain ⟨hp',hrec⟩ := Finset.mem_filter.mp hp
    have ht := (Finset.mem_sdiff.mp hp').1
    obtain ⟨hc,_,_,hram⟩ := rawCellFinite_spec R H hR Γ i S hS hI a (L*X) ((u*recordQuotientNorm i.1)*X) p ht
    obtain ⟨ht',_⟩ := Finset.mem_filter.mp ht
    obtain ⟨hpR,_,_,hs⟩ := Finset.mem_filter.mp ht'
    obtain ⟨ha,hb,hr,hco,hH⟩ := (mem_rawPairs a (L*X) p).mp hpR
    have hce := (excessContent_one_iff a p hco).mp hc
    have hrad := rawCellInterval_spec R H hR Γ i S hS hI a L l u X hX p hp'
    have hN : ((actualConductorData hC).candidateNorm (pairClass p):ℝ) < X := by
      have hh := hrad.2.trans_le hu
      exact (div_lt_one hX).mp hh
    refine ⟨ha,hb,hr,hce,Finset.mem_filter.mpr ⟨?_,?_,exactRawSample_classContent c p hce⟩⟩
    · exact (Set.Finite.mem_toFinset _).mpr hN
    · exact ⟨hX,pair_regular p ha hb,(classArchSigns_eq p).trans hs,he.symm ▸ hrad,hrec,hram⟩
  change 2*T.card ≤ Units.torsionOrder K*U.card
  rw [Finset.card_eq_sum_card_fiberwise (f:=pairClass) (t:=U) (fun p hp => (hT p hp).2.2.2.2),Finset.mul_sum]
  calc
    _ ≤ ∑ E ∈ U, Units.torsionOrder K := by
      apply Finset.sum_le_sum
      intro E _
      exact pairClassFiber_bound a 1 T (fun p hp => by
        obtain ⟨ha,hb,hr,hc,_⟩ := hT p hp
        exact ⟨ha,hb,hr,by simpa using hc⟩) E
    _ = _ := by simp [mul_comm]

theorem actualClassCell_lower {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (h : FiniteCutoffs (rootFamily R)) (c : ClassGroup (𝓞 K)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      2/(Units.torsionOrder K:ℝ)*rawCentralConstant hC*(actualTwistCells R H hR Γ).mass i - ε ≤
        ((actualClassCellSample R H Γ i h c X).card:ℝ)/X^(5/6:ℝ) := by
  let a := chosenContent c
  let w := (Units.torsionOrder K:ℝ)
  have hw : 0 < w := by dsimp [w,Units.torsionOrder]; exact_mod_cast Nat.card_pos (α:=Units.torsion K)
  let p := (actualTwistCells R H hR Γ).mass i
  have hp0 : 0 ≤ p := (actualTwistCells R H hR Γ).nonneg i
  by_cases hp : p = 0
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    simp only [show (actualTwistCells R H hR Γ).mass i = 0 from hp,mul_zero,zero_sub]
    exact (neg_nonpos.mpr hε.le).trans (by positivity)
  have hp' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have hS : twistSpecialPrimes H Γ ⊆ i.1.1 := cellSpecial_subset_of_pos R H hR Γ i hp'
  obtain ⟨l,u,hl,hu,hu',he⟩ := radialRecordEvent_interval H Γ i.2.1 i.2.2.2.1 i.2.2.2.2
  have hlu : l ≤ u := by
    by_contra! hn
    have hempty : radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 = ∅ := he.trans (Ico_eq_empty (not_lt_of_ge hn.le))
    have hzero : limitCell R H Γ i = ∅ := by unfold limitCell; rw [hempty,empty_prod]
    exact hp (by dsimp [p,actualTwistCells]; rw [hzero,measureReal_empty])
  let D := recordQuotientNorm i.1
  let μ := cellUnweightedMass R H Γ i
  let m := rawCentralConstant hC*p
  let V : ℝ → ℝ := fun L => (volume.real (archSignedCut L (u*D) i.2.2.1) -
    volume.real (archSignedCut L (l*D) i.2.2.1))/baseCovolume K
  have hD : 0 < D := recordQuotientNorm_pos _
  have hμ : 0 ≤ μ := cellUnweightedMass_nonneg R H Γ i
  let η := ε*w/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hVlim : Tendsto (fun L => μ*V L) atTop (𝓝 m) := by
    have ht := (((archSignedCut_limit (u*D) (mul_pos hu hD) i.2.2.1).sub
      (archSignedCut_limit (l*D) (mul_pos hl hD) i.2.2.1)).div_const (baseCovolume K)).const_mul μ
    have hm := cellMass_radial_normalized R H hR Γ i hS l u hl.le hlu hu' he
    have he' : μ*(((u*D)^(5/6:ℝ)*(signedShapeMoment i.2.2.1).toReal -
        (l*D)^(5/6:ℝ)*(signedShapeMoment i.2.2.1).toReal)/baseCovolume K) = m := by
      dsimp [μ,D,m,p]
      rw [hm]
      ring
    rw [he'] at ht
    exact ht
  obtain ⟨L,hL,hlower⟩ := (eventually_gt_atTop (0:ℝ)).and
    ((tendsto_order.mp hVlim).1 _ (show m-η < m by linarith)) |>.exists
  obtain ⟨B,hB,hBnd⟩ := rawCellRecordSet_tail R H hR Γ i a
  have hTail : Tendsto (fun S : Finset (FinitePrime K) => B*L^(5/6:ℝ)*primeSquareTail S) atTop (𝓝 0) := by
    simpa only [mul_zero] using (primeSquareTail_limit (K:=K)).const_mul (B*L^(5/6:ℝ))
  obtain ⟨S,hS0,hT⟩ := (eventually_ge_atTop (i.1.1 ∪ contentSupport a)).and
    (hTail.eventually_lt_const hη) |>.exists
  have hI : i.1.1 ⊆ S := Finset.subset_union_left.trans hS0
  have ha : contentSupport a ⊆ S := Finset.subset_union_right.trans hS0
  have hwild : wildPlaces K ⊆ S := (wild_subset_twistSpecialPrimes H Γ).trans (hS.trans hI)
  let C := cellCylinder R H hR Γ i S
  have hmass := cellUnweightedMass_le_fixed R H hR Γ i S hI hS
  have hV0 : 0 ≤ V L := by
    dsimp [V]
    apply div_nonneg (sub_nonneg.mpr ?_) baseCovolume_pos.le
    apply measureReal_mono _ ((measure_mono (show archSignedCut L (u*D) i.2.2.1 ⊆ archConductorCut L (u*D) from inter_subset_left)).trans_lt
      (archConductorCut_finite L (u*D) hL)).ne
    intro x hx
    exact ⟨⟨hx.1.1,hx.1.2.1,hx.1.2.2.trans_le (mul_le_mul_of_nonneg_right hlu hD.le)⟩,hx.2⟩
  have hf : m-η < fixedCylinderMass hC C*V L :=
    hlower.trans_le (mul_le_mul_of_nonneg_right hmass hV0)
  have hlim := rawCellInterval_limit R H hR Γ i hBW hA S hwild a L l u hL hlu
  have hlim' : Tendsto (fun X => ((rawCellInterval R H hR Γ i S a L l u X).card:ℝ)/X^(5/6:ℝ))
    atTop (𝓝 (fixedCylinderMass hC C*V L)) := by
    convert hlim using 1
    dsimp [V,C,D]
    ring
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_order.mp hlim').1 _ hf] with X hX hcount
  have hb := hBnd S L l u X hL hX hS hI ha
  have hcard := rawCellRecordSet_class_bound R H hR Γ i h c S hS hI L l u X hX hu' he
  have hcard' : (2:ℝ)*(rawCellRecordSet R H hR Γ i S a L l u X).card ≤
      w*(actualClassCellSample R H Γ i h c X).card := by dsimp [w,a]; exact_mod_cast hcard
  let P := X^(5/6:ℝ)
  have hP : 0 < P := Real.rpow_pos_of_pos hX _
  have hbound : ((rawCellInterval R H hR Γ i S a L l u X).card:ℝ)/P -
      (rawCellRecordSet R H hR Γ i S a L l u X).card/P ≤ B*L^(5/6:ℝ)*primeSquareTail S := by
    rw [← sub_div]
    apply (div_le_iff₀ hP).mpr
    apply hb.trans
    rw [Real.mul_rpow hL.le hX.le]
    dsimp [P]
    ring_nf
    exact le_rfl
  have hgood : m-2*η ≤ ((rawCellRecordSet R H hR Γ i S a L l u X).card:ℝ)/P := by
    change m-η < ((rawCellInterval R H hR Γ i S a L l u X).card:ℝ)/P at hcount
    linarith
  have hc : 2*((rawCellRecordSet R H hR Γ i S a L l u X).card:ℝ)/P ≤
      w*((actualClassCellSample R H Γ i h c X).card:ℝ)/P :=
    div_le_div_of_nonneg_right hcard' hP.le
  change 2/w*rawCentralConstant hC*p-ε ≤ _
  rw [show 2/w*rawCentralConstant hC*p = 2/w*m by dsimp [m]; ring]
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [mul_sub,show w*(2/w*m) = 2*m by field_simp]
  have hh : 2*(((rawCellRecordSet R H hR Γ i S a L l u X).card:ℝ)/P) ≤
      w*(((actualClassCellSample R H Γ i h c X).card:ℝ)/P) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact hc
  have hh' := mul_le_mul_of_nonneg_left hgood (by norm_num : (0:ℝ) ≤ 2)
  dsimp [η] at hh'
  change 2*m-w*ε ≤ w*(((actualClassCellSample R H Γ i h c X).card:ℝ)/P)
  nlinarith [mul_pos hw hε]

end SelmerRank
