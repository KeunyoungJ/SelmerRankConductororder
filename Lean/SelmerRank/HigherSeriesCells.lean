import SelmerRank.RawNegativeCount
import SelmerRank.FixedCylinderLimit
import SelmerRank.CellIntervalCount
import SelmerRank.ActualCellSubcount
import SelmerRank.ActualMatchingLimit
import SelmerRank.IncrementCells
import SelmerRank.HigherSeriesVolume

/-! Unweighted cell lower counts using the same marked series convergence. -/
set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawNegativeTruncation_series (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    {r : ℝ} (hr : 1 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : Finset (FinitePrime K)) (C : LocalCylinderData S)
      (hS : wildPlaces K ⊆ S) (a : IntegralContent K) (Z W Y : ℝ) (s : RealPlaces K → Bool), 0 < Z → 1 ≤ Y →
      |((rawOutsideGoodSet hC C a Z W s).card:ℝ) - ∑ J ∈ negativeCutoff K Y, rawNegativeTerm hC C hS J a Z W s| ≤
        B*Z^(r-1/6)/Y^(1/2:ℝ) := by
  obtain ⟨B,hB,hbound⟩ := rawPairMoment_series hA hC hr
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

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem fixedCylinder_limit_scaled_series (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (hS : wildPlaces K ⊆ S)
    (a : IntegralContent K) (s : RealPlaces K → Bool) (W : ℝ) :
    Tendsto (fun Z : ℝ => ((rawOutsideGoodSet hC C a Z (Z*W) s).card:ℝ)/Z^(5/6:ℝ)) atTop
      (𝓝 (fixedCylinderMass hC C*volume.real (archSignedCut (1:ℝ) W s)/baseCovolume K)) := by
  let η := sieveEta K
  have hη : 0 < η := sieveEta_pos
  have hηe : latticeSaving K = 64*η := by dsimp [η,sieveEta]; ring
  obtain ⟨B,hB,hb⟩ := rawNegativeTruncation_series hA hC (r:=1+η/8) (by linarith)
  obtain ⟨D,hD,hd⟩ := negativeDiscrepancy hBW hC hSt C hS a s
  let Y : ℝ → ℝ := fun Z => Z^η
  let A : ℝ → ℝ := fun Z => ((rawOutsideGoodSet hC C a Z (Z*W) s).card:ℝ)
  let Q := cylinderMass C*volume.real (archSignedCut (1:ℝ) W s)/baseCovolume K
  let F : ℝ → ℝ := fun Z => Q*(∑ J ∈ negativeCutoff K (Y Z), negativeHaar hC S J)
  let T : ℝ → ℝ := fun Z => ∑ J ∈ negativeCutoff K (Y Z), rawNegativeTerm hC C hS J a Z (Z*W) s
  have hY : Tendsto Y atTop atTop := tendsto_rpow_atTop hη
  have hF := ((negativeHaar_limit hC hSt S).comp hY).const_mul Q
  have hF' : Tendsto F atTop (𝓝 (fixedCylinderMass hC C*volume.real (archSignedCut (1:ℝ) W s)/baseCovolume K)) := by
    change Tendsto F atTop (𝓝 (Q*(∏' v : FinitePrime K, if v ∈ S then 1 else localDensity hC v 0))) at hF
    convert hF using 1
    unfold Q fixedCylinderMass
    ring
  have herr : Tendsto (fun Z : ℝ => A Z/Z^(5/6:ℝ)-F Z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun Z : ℝ => B*Z^(-(3*η/8))+D*Z^(-(50*η))) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using
        (((tendsto_rpow_neg_atTop (show 0 < 3*η/8 by positivity)).const_mul B).add
          ((tendsto_rpow_neg_atTop (show 0 < 50*η by positivity)).const_mul D))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Z hZ
    have hz := zero_lt_one.trans_le hZ
    have hy : 1 ≤ Y Z := Real.one_le_rpow hZ hη.le
    have h₁ := hb S C hS a Z (Z*W) (Y Z) s hz hy
    have h₂ := hd Z (Z*W) (Y Z) hZ hy
    have hv : volume.real (archSignedCut Z (Z*W) s) =
        Z^(5/6:ℝ)*volume.real (archSignedCut 1 W s) := by
      have hh := archSignedCut_scale 1 W Z hz s
      rw [mul_one] at hh
      rw [Measure.real_def,hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hz.le _),Measure.real_def]
    rw [hv] at h₂
    have h₂' : |T Z-Z^(5/6:ℝ)*F Z| ≤ D*Z^(5/6-latticeSaving K)*(Y Z)^14 := by
      convert h₂ using 1
      congr 1
      dsimp [T,F,Q]
      ring
    have h₁' : |A Z-T Z| ≤ B*Z^(1+η/8-1/6)/(Y Z)^(1/2:ℝ) := h₁
    have he : ‖A Z/Z^(5/6:ℝ)-F Z‖ = |(A Z-T Z)+(T Z-Z^(5/6:ℝ)*F Z)|/Z^(5/6:ℝ) := by
      have hh : A Z/Z^(5/6:ℝ)-F Z = ((A Z-T Z)+(T Z-Z^(5/6:ℝ)*F Z))/Z^(5/6:ℝ) := by
        field_simp [Real.rpow_pos_of_pos hz (5/6:ℝ) |>.ne']
        ring
      rw [Real.norm_eq_abs,hh,abs_div,abs_of_pos (Real.rpow_pos_of_pos hz _)]
    rw [he]
    calc
      _ ≤ (|A Z-T Z|+|T Z-Z^(5/6:ℝ)*F Z|)/Z^(5/6:ℝ) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ ≤ (B*Z^(1+η/8-1/6)/(Y Z)^(1/2:ℝ) + D*Z^(5/6-latticeSaving K)*(Y Z)^14)/Z^(5/6:ℝ) :=
        div_le_div_of_nonneg_right (add_le_add h₁' h₂') (by positivity)
      _ = _ := by
        rw [add_div]
        congr 1
        · dsimp [Y]
          rw [div_div,mul_div_assoc,← Real.rpow_mul hz.le,← Real.rpow_add hz,← Real.rpow_sub hz]
          congr 2
          ring
        · dsimp [Y]
          rw [mul_assoc,mul_div_assoc,← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz,← Real.rpow_sub hz]
          congr 2
          push_cast
          rw [hηe]
          ring
  have hh := herr.add hF'
  simpa only [zero_add,sub_add_cancel] using hh

theorem fixedCylinder_limit_series (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (hS : wildPlaces K ⊆ S)
    (a : IntegralContent K) (s : RealPlaces K → Bool) (L W : ℝ) (hL : 0 < L) :
    Tendsto (fun X : ℝ => ((rawOutsideGoodSet hC C a (L*X) (W*X) s).card:ℝ)/X^(5/6:ℝ)) atTop
      (𝓝 (fixedCylinderMass hC C*volume.real (archSignedCut L W s)/baseCovolume K)) := by
  have h := ((fixedCylinder_limit_scaled_series hBW hA hC hSt C hS a s (W/L)).comp
    ((tendsto_const_mul_atTop_of_pos hL).mpr tendsto_id : Tendsto (fun X : ℝ => L*X) atTop atTop)).const_mul (L^(5/6:ℝ))
  have hv : volume.real (archSignedCut L W s) =
      L^(5/6:ℝ)*volume.real (archSignedCut 1 (W/L) s) := by
    have he := archSignedCut_scale 1 (W/L) L hL s
    rw [mul_one, mul_div_cancel₀ W hL.ne'] at he
    rw [Measure.real_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le _),Measure.real_def]
  rw [hv]
  have he : L^(5/6:ℝ)*(fixedCylinderMass hC C*volume.real (archSignedCut 1 (W/L) s)/baseCovolume K) =
    fixedCylinderMass hC C*(L^(5/6:ℝ)*volume.real (archSignedCut 1 (W/L) s))/baseCovolume K := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  simp only [Function.comp_apply]
  rw [show L*X*(W/L) = W*X by field_simp,Real.mul_rpow hL.le hX.le]
  field_simp [Real.rpow_pos_of_pos hL (5/6:ℝ) |>.ne',Real.rpow_pos_of_pos hX (5/6:ℝ) |>.ne']

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawCellInterval_limit_series {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) (a : IntegralContent K)
    (L l u : ℝ) (hL : 0 < L) (hlu : l ≤ u) :
    Tendsto (fun X : ℝ => ((rawCellInterval R H hR Γ i S a L l u X).card:ℝ)/X^(5/6:ℝ)) atTop
      (𝓝 (fixedCylinderMass hC (cellCylinder R H hR Γ i S) *
        (volume.real (archSignedCut L (u*recordQuotientNorm i.1) i.2.2.1) -
         volume.real (archSignedCut L (l*recordQuotientNorm i.1) i.2.2.1))/baseCovolume K)) := by
  let C := cellCylinder R H hR Γ i S
  let hSt := localRootStability_conductor R hR
  have h₁ := fixedCylinder_limit_series hBW hA hC hSt C hS a i.2.2.1 L (u*recordQuotientNorm i.1) hL
  have h₂ := fixedCylinder_limit_series hBW hA hC hSt C hS a i.2.2.1 L (l*recordQuotientNorm i.1) hL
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

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem actualClassCell_lower_series {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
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
  have hlim := rawCellInterval_limit_series R H hR Γ i hBW hA S hwild a L l u hL hlu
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

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem actualCellCount_lower_series {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (h : FiniteCutoffs (rootFamily R)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, centralCountConstant hC*(actualTwistCells R H hR Γ).mass i - ε ≤
      actualCellCount R H Γ i h X/X^(5/6:ℝ) := by
  let n := (NumberField.classNumber K:ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast NumberField.classNumber_pos K
  have h := fun c : ClassGroup (𝓞 K) => actualClassCell_lower_series R H hR Γ i hBW hA h c (ε/n) (div_pos hε hn)
  filter_upwards [eventually_all.mpr h] with X hX
  rw [actualCellCount_class_sum,Finset.sum_div]
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (ClassGroup (𝓞 K)))) (fun c _ => hX c)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hb
  change n*(2/(Units.torsionOrder K:ℝ)*rawCentralConstant hC*(actualTwistCells R H hR Γ).mass i-ε/n) ≤ _ at hb
  have he : n*(2/(Units.torsionOrder K:ℝ)*rawCentralConstant hC*(actualTwistCells R H hR Γ).mass i-ε/n) =
      centralCountConstant hC*(actualTwistCells R H hR Γ).mass i-ε := by
    unfold centralCountConstant
    field_simp [hn.ne',show (Units.torsionOrder K:ℝ) ≠ 0 by unfold Units.torsionOrder; exact_mod_cast Nat.card_pos.ne']
    dsimp [n]
    ring
  rwa [he] at hb

theorem actualCell_subcounts_series {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (h : FiniteCutoffs (rootFamily R)) :
    ∃ A : ℝ → ℝ, Tendsto (fun X => A X/(centralCountConstant hC*X^(5/6:ℝ))) atTop
      (𝓝 ((actualTwistCells R H hR Γ).mass i)) ∧
      ∀ᶠ X in atTop, A X ≤ ∑ E ∈ sample (rootFamily R) h X, ind ((actualTwistCells R H hR Γ).inside i X E) := by
  let c := centralCountConstant hC
  let p := (actualTwistCells R H hR Γ).mass i
  let N := actualCellCount R H Γ i h
  have hc : 0 < c := centralCountConstant_positive hC (localRootStability_conductor R hR)
  let A : ℝ → ℝ := fun X => min (c*X^(5/6:ℝ)*p) (N X)
  refine ⟨A,?_,Eventually.of_forall (fun X => min_le_right _ _)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hε : 0 < (p-a)*c/2 := by positivity
    filter_upwards [eventually_gt_atTop (0:ℝ),actualCellCount_lower_series R H hR Γ i hBW hA h _ hε] with X hX hbound
    have hP := Real.rpow_pos_of_pos hX (5/6:ℝ)
    have hcp := mul_pos hc hP
    change a < min (c*X^(5/6:ℝ)*p) (N X)/(c*X^(5/6:ℝ))
    rw [lt_div_iff₀ hcp,lt_min_iff]
    refine ⟨by nlinarith [mul_lt_mul_of_pos_left ha hcp],?_⟩
    have hh : c*a < N X/X^(5/6:ℝ) := by
      change c*p-(p-a)*c/2 ≤ N X/X^(5/6:ℝ) at hbound
      nlinarith [mul_pos (sub_pos.mpr ha) hc]
    have hh' := (lt_div_iff₀ hP).mp hh
    linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    have hcp := mul_pos hc (Real.rpow_pos_of_pos hX (5/6:ℝ))
    change min (c*X^(5/6:ℝ)*p) (N X)/(c*X^(5/6:ℝ)) < b
    rw [div_lt_iff₀ hcp]
    exact (min_le_left _ _).trans_lt (by nlinarith [mul_lt_mul_of_pos_left hb hcp])

end SelmerRank

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {F : Family K} {h : FiniteCutoffs F}
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
variable (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hcut : FiniteCutoffs (rootFamily R))
include hBW hA hP in

theorem actualCells_unweighted_series :
    Populated (rootFamily R) hcut ∧
    ∀ Γ, (actualTwistCells R H hR Γ).LowerCounts (rootFamily R) hcut (fun _ => 1) 1 := by
  let hS := localRootStability_conductor R hR
  obtain ⟨_,hd,hden⟩ := actualUnweightedDenominator_series hBW hA hC hS hP (rootNegative R) hcut
  have hc := centralCountConstant_positive hC hS
  refine ⟨populated_of_estimate _ _ hc hd hden,?_⟩
  intro Γ
  apply SampleCells.lowerCounts_of_subcounts _ _ _ hc (denominator_equiv hc hd hden)
  intro i
  simpa only [one_mul,mul_one] using actualCell_subcounts_series R H hR Γ i hBW hA hcut

end SelmerRank
