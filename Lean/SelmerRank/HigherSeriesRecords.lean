import SelmerRank.RawRecordTail
import SelmerRank.RawRecordSaving
import SelmerRank.RawRecordWeightedTail
import SelmerRank.DiscSquareTruncation
import SelmerRank.DiscSquareVolume
import SelmerRank.CellPairVolume
import SelmerRank.QuarticCellVolumeBounds
import SelmerRank.HigherSeriesMoment

/-! The record tail and cell comparison using marked series convergence. -/
set_option autoImplicit false
noncomputable section
open Filter NumberField
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawPairBudget_tail_series (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (Z T : ℝ), 0 < Z → 0 < T →
      (((rawPairs a Z).filter fun p => T < rawPairBudget hC a p).card:ℝ) ≤ C*Z^(s-1/6)/T^s := by
  obtain ⟨C,hC0,hbound⟩ := rawPairMoment_series hA hC hs
  refine ⟨C,hC0,fun a Z T hZ hT => ?_⟩
  let U := (rawPairs a Z).filter fun p => T < rawPairBudget hC a p
  have hb := hbound a Z U (excessContent a) hZ (fun p hp => by
    obtain ⟨ha,hb,hr,hc,hH⟩ := (mem_rawPairs a Z p).mp (Finset.mem_filter.mp hp).1
    exact ⟨ha,hb,hr,excessContent_spec a p hc,hH.le⟩)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
  calc
    (U.card:ℝ)*T^s = ∑ _ ∈ U, T^s := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ U, (rawPairBudget hC a p)^s := Finset.sum_le_sum fun p hp =>
      Real.rpow_le_rpow hT.le (Finset.mem_filter.mp hp).2.le (by linarith)
    _ ≤ _ := hb

theorem rawRecordNorm_tail_series (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z Y : ℝ, 0 < Z → 0 < Y →
      (((rawPairs a Z).filter fun p => orderProduct (recordFixedOrder a S)*Y < rawRecordNorm S p).card:ℝ) ≤
        C*(Z^(s-1/6)/Y^(s/26)+Z^(5/6:ℝ)/Y^(1/8:ℝ)) := by
  obtain ⟨C,hC0,hbudget⟩ := rawPairBudget_tail_series hA hC hs
  obtain ⟨D,hD0,hcommon⟩ := commonPrimeIdeal_tail a
  refine ⟨C+D,by positivity,fun Z Y hZ hY => ?_⟩
  let U := (rawPairs a Z).filter fun p => Y^(1/26:ℝ) < rawPairBudget hC a p
  let V := (rawPairs a Z).filter fun p => Y^(1/4:ℝ) < excessNorm (commonPrimeIdeal p)
  have hsub : (rawPairs a Z).filter (fun p => orderProduct (recordFixedOrder a S)*Y < rawRecordNorm S p) ⊆ U∪V := by
    intro p hp
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb,_,hc,_⟩ := (mem_rawPairs a Z p).mp hp
    have hbnd := rawRecordNorm_le hC a (excessContent a p) S hS p ha hb (excessContent_spec a p hc)
    let t := excessNorm (excessContent a p)
    let d := ((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ)
    let j := excessNorm (commonPrimeIdeal p)
    let C₀ := orderProduct (recordFixedOrder a S)
    have h0 := orderProduct_pos _ (recordFixedOrder_cofinite a S)
    have ht := excessNorm_one_le (excessContent a p)
    have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast Nat.succ_le_of_lt (conductorQuotient_norm_pos hC (pairClass p))
    have hj := excessNorm_one_le (commonPrimeIdeal p)
    change rawRecordNorm S p ≤ C₀*t^13*d^3*j^2 at hbnd
    by_contra hn
    have hU : t*d ≤ Y^(1/26:ℝ) := le_of_not_gt fun hh => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hh⟩))
    have hV : j ≤ Y^(1/4:ℝ) := le_of_not_gt fun hh => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hh⟩))
    have hd' : d^3 ≤ d^13 := pow_le_pow_right₀ hd (by decide)
    have hh : t^13*d^3 ≤ (t*d)^13 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
    have hU' : (t*d)^13 ≤ Y^(1/2:ℝ) := by
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ t*d) hU 13
      rwa [← Real.rpow_mul_natCast hY.le,show (1/26:ℝ)*(13:ℕ)=1/2 by norm_num] at he
    have hV' : j^2 ≤ Y^(1/2:ℝ) := by
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ j) hV 2
      rwa [← Real.rpow_mul_natCast hY.le,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num] at he
    apply hl.not_ge
    calc
      _ ≤ C₀*t^13*d^3*j^2 := hbnd
      _ = C₀*(t^13*d^3)*j^2 := by ring
      _ ≤ C₀*Y^(1/2:ℝ)*Y^(1/2:ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hh.trans hU') h0.le) hV' (by positivity) (by positivity)
      _ = C₀*Y := by rw [mul_assoc,← Real.rpow_add hY,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  have hU := hbudget a Z (Y^(1/26:ℝ)) hZ (by positivity)
  have hV := hcommon Z (Y^(1/4:ℝ)) hZ (by positivity)
  rw [← Real.rpow_mul hY.le,show (1/26:ℝ)*s=s/26 by ring] at hU
  rw [← Real.rpow_mul hY.le,show (1/4:ℝ)*(1/2)=1/8 by norm_num] at hV
  calc
    _ ≤ ((U∪V).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (U.card:ℝ)+V.card := by exact_mod_cast Finset.card_union_le U V
    _ ≤ C*Z^(s-1/6)/Y^(s/26)+D*Z^(5/6:ℝ)/Y^(1/8:ℝ) := add_le_add hU hV
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD0) (by positivity)
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) (by positivity)

end SelmerRank

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawRecordNorm_powerSaving_series (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      (((rawPairs a Z).filter fun p => orderProduct (recordFixedOrder a S)*Z^b < rawRecordNorm S p).card:ℝ) ≤
        C*Z^(5/6-b/52) := by
  let s := 1+b/104
  have hs : 1 < s := by dsimp [s]; linarith
  obtain ⟨C,hC0,hC'⟩ := rawRecordNorm_tail_series hA hC a S hS hs
  refine ⟨2*C,by positivity,fun Z hZ => ?_⟩
  have hZ0 := zero_lt_one.trans_le hZ
  have hh := hC' Z (Z^b) hZ0 (by positivity)
  rw [← Real.rpow_mul hZ0.le,← Real.rpow_mul hZ0.le,← Real.rpow_sub hZ0,← Real.rpow_sub hZ0] at hh
  have he₁ : s-1/6-b*(s/26) ≤ 5/6-b/52 := by dsimp [s]; nlinarith
  have he₂ : (5/6:ℝ)-b*(1/8) ≤ 5/6-b/52 := by linarith
  refine hh.trans (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_rpow_of_exponent_le hZ he₁)
      (Real.rpow_le_rpow_of_exponent_le hZ he₂)) hC0) (le_of_eq ?_))
  ring

end SelmerRank

set_option autoImplicit false
noncomputable section
open WeierstrassCurve NumberField Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawRecordNorm_weighted_saving_series (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (a : IntegralContent K) (S : Finset (FinitePrime K))
    (hS : wildPlaces K ∪ contentSupport a ⊆ S) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      ∑ p ∈ (rawPairs a Z).filter (fun p => orderProduct (recordFixedOrder a S)*Z^b < rawRecordNorm S p),
        (3:ℝ)^(rawRecordedPrimes p).card ≤ C*Z^(5/6-b/104) := by
  obtain ⟨C,hC₀,hC'⟩ := rawRecordNorm_powerSaving_series hA hC a S hS b hb
  obtain ⟨D,hD,hD'⟩ := rawRecordTermCount_bound a (b/104) (by positivity)
  refine ⟨C*D,by positivity,fun Z hZ => ?_⟩
  let T := (rawPairs a Z).filter (fun p => orderProduct (recordFixedOrder a S)*Z^b < rawRecordNorm S p)
  have hZ0 := zero_lt_one.trans_le hZ
  calc
    _ ≤ ∑ _p ∈ T, D*Z^(b/104) := Finset.sum_le_sum fun p hp => hD' Z hZ0 p (Finset.mem_filter.mp hp).1
    _ = (T.card:ℝ)*(D*Z^(b/104)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C*Z^(5/6-b/52)*(D*Z^(b/104)) := mul_le_mul_of_nonneg_right (hC' Z hZ) (by positivity)
    _ = _ := by
      rw [show C*Z^(5/6-b/52)*(D*Z^(b/104)) = C*D*(Z^(5/6-b/52)*Z^(b/104)) by ring,← Real.rpow_add hZ0]
      congr 2
      ring

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter WeierstrassCurve
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawSquareFreeOutside_truncation_series (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (a : IntegralContent K) (S : Finset (FinitePrime K))
    (hS : wildPlaces K ∪ contentSupport a ⊆ S) (b : ℝ) (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (C : LocalCylinderData S) (Z W : ℝ) (s : RealPlaces K → Bool),
      1 ≤ Z → ∀ Y ≥ orderProduct (recordFixedOrder a S)*Z^b,
      |((rawSquareFreeOutside C a Z W s).card : ℝ) -
        ∑ J ∈ negativeCutoff K Y, rawDiscSquareTerm C J a Z W s| ≤ B*Z^(5/6-b/104) := by
  obtain ⟨B,hB,hbound⟩ := rawRecordNorm_weighted_saving_series hA hC a S hS b hb
  refine ⟨B,hB,?_⟩
  intro C Z W s hZ Y hY
  let T := rawCylinderBase C a Z W s
  let bad := fun p : Pair K => rawRecordedPrimes p \ S
  have he : ((rawSquareFreeOutside C a Z W s).card:ℝ) = ∑ p ∈ T, negativeSum (bad p) := by
    simp_rw [negativeSum,alternating_powerset,bad,Finset.sdiff_eq_empty_iff_subset]
    rw [rawSquareFreeOutside,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> norm_num
  rw [he]
  simp_rw [rawDiscSquareTerm_eq _ _ _ (fun v hv => hS (Finset.mem_union_right _ hv))]
  rw [Finset.sum_comm]
  simp_rw [← negativeTruncated_reindex]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let D := orderProduct (recordFixedOrder a S)*Z^b
  calc
    _ ≤ ∑ p ∈ T, if D < rawRecordNorm S p then (3:ℝ)^(rawRecordedPrimes p).card else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have hsub : bad p ⊆ rawRecordedPrimes p := Finset.sdiff_subset
      by_cases hlarge : D < rawRecordNorm S p
      · rw [ite_eq_left hlarge]
        exact (negativeTruncated_abs_bound _ _).trans
          (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub))
      · rw [ite_eq_right hlarge, negativeTruncated_eq_of_norm_le
          ((primeSetNorm_record_le a Z p hp' S (bad p) hsub).trans ((le_of_not_gt hlarge).trans hY)),
          sub_self,abs_zero]
    _ ≤ ∑ p ∈ rawPairs a Z, if D < rawRecordNorm S p then (3:ℝ)^(rawRecordedPrimes p).card else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by split <;> positivity)
    _ ≤ _ := by rw [← Finset.sum_filter]; exact hbound Z hZ

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawSquareFreeOutside_estimate_series (hBW : BarroeroWidmerInput)
    (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    (C : LocalCylinderData S) (s : RealPlaces K → Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Z W : ℝ, 1 ≤ Z →
      |((rawSquareFreeOutside C a Z W s).card : ℝ) - squareFreeVolume C Z W s| ≤
      B*Z^(5/6-sieveEta K/104) := by
  let b := sieveEta K
  have hb : 0 < b := sieveEta_pos
  have hw : wildPlaces K ⊆ S := fun _ hv => hS (Finset.mem_union_left _ hv)
  obtain ⟨A,hA₀,h₁⟩ := rawSquareFreeOutside_truncation_series hA hC a S hS b hb
  obtain ⟨D,hD,h₂⟩ := rawDiscSquare_discrepancy hBW a C s
  obtain ⟨E,hE,h₃⟩ := discSquareHaar_truncation S hw
  let L := max 1 (orderProduct (recordFixedOrder a S))
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ := zero_lt_one.trans_le hL
  let F := (shapeMeasure K univ).toReal/baseCovolume K
  have hc := baseCovolume_pos (K:=K)
  have hF : 0 ≤ F := div_nonneg ENNReal.toReal_nonneg hc.le
  refine ⟨A+D*L^6+E*F,by positivity,?_⟩
  intro Z W hZ
  let Y := L*Z^b
  have hz := zero_lt_one.trans_le hZ
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hZ hb.le)
  have hYL : orderProduct (recordFixedOrder a S)*Z^b ≤ Y :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.le _)
  let T := ∑ J ∈ negativeCutoff K Y, rawDiscSquareTerm C J a Z W s
  let V := cylinderMass C*volume.real (archSignedCut Z W s)/baseCovolume K
  let U := (∑ J ∈ negativeCutoff K Y, discSquareHaar S J)*V
  let P := Z^(5/6-b/104)
  let N := ((rawSquareFreeOutside C a Z W s).card:ℝ)
  have hNT : |N-T| ≤ A*P := h₁ C Z W s hZ Y hYL
  have hTU : |T-U| ≤ D*L^6*P := by
    apply (h₂ Z W Y hZ hY).trans
    dsimp [Y,P]
    rw [mul_pow,← Real.rpow_mul_natCast hz.le]
    push_cast
    rw [show D*Z^(5/6-latticeSaving K)*(L^6*Z^(b*6)) =
      D*L^6*(Z^(5/6-latticeSaving K)*Z^(b*6)) by ring,← Real.rpow_add hz]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hZ
    have he : latticeSaving K = 64*b := by dsimp [b,sieveEta]; ring
    rw [he]
    linarith
  have hV : 0 ≤ V := div_nonneg (mul_nonneg (cylinderMass_nonneg C) measureReal_nonneg) hc.le
  have hV' : V ≤ F*Z^(5/6:ℝ) := by
    dsimp [V,F]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    calc
      _ ≤ volume.real (archSignedCut Z W s) := mul_le_of_le_one_left measureReal_nonneg (cylinderMass_le_one C)
      _ ≤ _ := (archSignedCut_real_le_shell Z W hz s).trans_eq (mul_comm _ _)
  have hUV : |U-squareFreeVolume C Z W s| ≤ E*F*P := by
    unfold U squareFreeVolume
    change |(∑ J ∈ negativeCutoff K Y, discSquareHaar S J)*V -
      (∏' v : FinitePrime K, (1-discSquareMass S v))*V| ≤ _
    rw [← sub_mul,abs_mul,abs_of_nonneg hV]
    have hY' : Z^b ≤ Y := le_mul_of_one_le_left (by positivity) hL
    have hy : 0 < Y := zero_lt_one.trans_le hY
    calc
      _ ≤ (E/Y^(1/2:ℝ))*(F*Z^(5/6:ℝ)) := mul_le_mul (h₃ Y hY) hV' hV (by positivity)
      _ ≤ (E/(Z^b)^(1/2:ℝ))*(F*Z^(5/6:ℝ)) := by
        gcongr
      _ = E*F*Z^(5/6-b/2) := by
        rw [← Real.rpow_mul hz.le,Real.rpow_sub hz]
        rw [show b/2 = b*(1/2) by ring]
        ring
      _ ≤ E*F*P := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)
  change |N-squareFreeVolume C Z W s| ≤ (A+D*L^6+E*F)*P
  rw [show N-squareFreeVolume C Z W s = (N-T)+((T-U)+(U-squareFreeVolume C Z W s)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans
    ((add_le_add hNT (add_le_add hTU hUV)).trans_eq (by ring))

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical ENNReal nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem exactRawCell_uniform_volume_series {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K) (a : IntegralContent K) :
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
    obtain ⟨B,hB,hcount⟩ := rawSquareFreeOutside_estimate_series hBW hA hC a S hS C i.2.2.1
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

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticComparison
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

theorem rawCellSample_shell_saving_series (hR : LocalRootStability R) (hBW : BarroeroWidmerInput)
    (hA : MarkedSeriesConvergence K) (a : IntegralContent K) :
    UniformShellSaving (fun X Z => rawCellSample R H Γ i a X (2*Z) - rawCellSample R H Γ i a X Z -
      cellShellVolume R H Γ i X Z) := by
  obtain ⟨B, hB, h⟩ := exactRawCell_uniform_volume_series R H hR Γ i hBW hA a
  let b := (5/6:ℝ) - sieveEta K / 104
  refine ⟨b, B*(2^b+1), 2, ?_, ?_, by positivity, le_rfl, ?_⟩
  · dsimp [b]
    linarith [sieveEta_le (K := K)]
  · dsimp [b]
    linarith [sieveEta_pos (K := K)]
  intro X Z hX hZ
  dsimp only [rawCellSample,cellShellVolume]
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (h X (2*Z) hX (by linarith)) (h X Z hX (by linarith))).trans_eq ?_)
  change B*(2*Z)^b+B*Z^b = B*(2^b+1)*Z^b
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ Z)]
  ring

end SelmerRank.QuarticComparison
