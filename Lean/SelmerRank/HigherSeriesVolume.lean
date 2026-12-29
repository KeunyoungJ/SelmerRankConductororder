import SelmerRank.RawPairSieve
import SelmerRank.RawTruncation
import SelmerRank.UniformPairVolume
import SelmerRank.QuarticShellAggregation
import SelmerRank.UnweightedCentralCount
import SelmerRank.HigherSeriesMoment

/-! Replace the moment input in the unweighted central count and in the
uniform shell volume estimate by marked series convergence. -/
set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawPairSieve_error_series (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (Z Y : ℝ) (T : Finset (Pair K))
      (excess : Pair K → IntegralContent K) (test : Pair K → Finset (FinitePrime K) → ℝ),
      0 < Z → 1 ≤ Y →
      (∀ p ∈ T, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
        contentIdeal p = (a.val:NFFractionalIdeal K)*((excess p).val:NFFractionalIdeal K) ∧ pairHeightAt a p ≤ Z) →
      (∀ p ∈ T, ∀ I, |test p I| ≤ 1) →
      |(∑ p ∈ T, pairSieveSum hC (pairClass p) (excess p) (test p)) -
        ∑ p ∈ T, pairSieveTruncated hC (pairClass p) (excess p) Y (test p)| ≤
        C * Z^(s-1/6) / Y^(1/2:ℝ) := by
  obtain ⟨C,hC0,hbound⟩ := rawPairMoment_series hA hC hs
  let B := (3:ℝ)^(smallPrimes_finite K 8).toFinset.card
  have hB : 0 ≤ B := by positivity
  refine ⟨B*C,mul_nonneg hB hC0,?_⟩
  intro a Z Y T excess test hZ hY hT ht
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ T, B*(sieveBudget hC (pairClass p) (excess p))^s / Y^(1/2:ℝ) :=
      Finset.sum_le_sum fun p hp => pairSieveTruncated_error hC _ _ hY hs.le _ (ht p hp)
    _ = B * (∑ p ∈ T, (sieveBudget hC (pairClass p) (excess p))^s) / Y^(1/2:ℝ) := by
      rw [Finset.mul_sum,Finset.sum_div]
    _ ≤ B*(C * Z^(s-1/6))/Y^(1/2:ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound a Z T excess hZ hT) hB) (by positivity)
    _ = _ := by ring

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawExactCount_truncation_series (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (X Z Y : ℝ), 0 < Z → 1 ≤ Y →
      |((exactRawSample hC a X Z).card:ℝ)-
        ∑ i ∈ signedSieveCutoff K Y, (-1:ℝ)^(sieveIndexNegative i).card*rawIndexCount hC hS hP a i X Z| ≤
        C*Z^(s-1/6)/Y^(1/2:ℝ) := by
  obtain ⟨C,hC0,h⟩ := rawPairSieve_error_series hA hC hs
  refine ⟨C,hC0,?_⟩
  intro a X Z Y hZ hY
  rw [exactRawSample_sieve_sum,← rawTruncatedCount_reindex hC hS hP a X Z Y]
  apply h a Z Y (rawPairs a Z) (excessContent a) _ hZ hY
  · intro p hp
    obtain ⟨ha,hb,hr,hc,hH⟩ := (mem_rawPairs a Z p).mp hp
    exact ⟨ha,hb,hr,excessContent_spec a p hc,hH.le⟩
  · intro p hp I
    unfold ind
    split_ifs <;> norm_num

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

private theorem uniform_pair_errors_series {Z : ℝ} (hZ : 1 ≤ Z) :
    let Y := Z^(sieveEta K)
    Z^(1+sieveEta K/8-1/6)/Y^(1/2:ℝ) ≤ Z^(pairVolumeExponent K) ∧
    Z^(5/6-latticeSaving K)*Y^16 ≤ Z^(pairVolumeExponent K) ∧
    Z^(5/6:ℝ)/Y^(1/2:ℝ) ≤ Z^(pairVolumeExponent K) := by
  have hz := zero_lt_one.trans_le hZ
  have he : latticeSaving K = 64*sieveEta K := by unfold sieveEta; ring
  dsimp only [pairVolumeExponent]
  refine ⟨?_,?_,?_⟩
  · rw [← Real.rpow_mul hz.le,← Real.rpow_sub hz]
    apply Real.rpow_le_rpow_of_exponent_le hZ
    linarith
  · rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz]
    apply Real.rpow_le_rpow_of_exponent_le hZ
    push_cast
    linarith [sieveEta_pos (K:=K)]
  · rw [← Real.rpow_mul hz.le,← Real.rpow_sub hz]
    apply Real.rpow_le_rpow_of_exponent_le hZ
    linarith [sieveEta_pos (K:=K)]

theorem exactRawSample_uniform_volume_series (hBW : BarroeroWidmerInput)
    (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (a : IntegralContent K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 1 ≤ Z →
      |((exactRawSample hC a X Z).card:ℝ) - rawPairVolume hC X Z| ≤ B*Z^(pairVolumeExponent K) := by
  obtain ⟨C,hC₀,h₁⟩ := rawExactCount_truncation_series hA hC hS hP
    (s:=1+sieveEta K/8) (by linarith [sieveEta_pos (K:=K)])
  obtain ⟨D,hD,h₂⟩ := rawTruncatedCount_error hBW hC hS hP a
  obtain ⟨E,hE,h₃⟩ := signedVolumeSeries_truncation hC hS
  let c := baseCovolume K
  have hc : 0 < c := baseCovolume_pos
  refine ⟨C+D+E/c,by positivity,?_⟩
  intro X Z hZ
  let Y := Z^(sieveEta K)
  have hY : 1 ≤ Y := Real.one_le_rpow hZ (sieveEta_pos (K:=K)).le
  have hz := zero_lt_one.trans_le hZ
  let T := ∑ i ∈ signedSieveCutoff K Y, (-1:ℝ)^(sieveIndexNegative i).card*rawIndexCount hC hS hP a i X Z
  let V := (∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z)/c
  let A := ((exactRawSample hC a X Z).card:ℝ)
  let P := Z^(pairVolumeExponent K)
  obtain ⟨e₁,e₂,e₃⟩ := uniform_pair_errors_series (K:=K) hZ
  have hAT : |A-T| ≤ C*P := by
    apply (h₁ a X Z Y hz hY).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left e₁ hC₀
  have hTV : |T-V| ≤ D*P := by
    apply (h₂ X Z Y hZ hY).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left e₂ hD
  have hVM : |V-rawPairVolume hC X Z| ≤ E/c*P := by
    rw [abs_sub_comm]
    unfold V rawPairVolume
    rw [← sub_div,abs_div,abs_of_pos hc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    apply (h₃ X Z Y hz hY).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left e₃ hE
  change |A-rawPairVolume hC X Z| ≤ (C+D+E/c)*P
  rw [show A-rawPairVolume hC X Z = (A-T)+((T-V)+(V-rawPairVolume hC X Z)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans
    ((add_le_add hAT (add_le_add hTV hVM)).trans_eq (by ring))

end SelmerRank

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticComparison
open HomogeneousDiscriminant QuarticDescent QuarticPoint
variable {K : Type} [Field K] [NumberField K]

theorem rawShellVolume_sample_saving_series (hBW : BarroeroWidmerInput)
    (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (A : IntegralContent K) :
    UniformShellSaving (fun X Z=>
      ((exactRawSample hC A X (2*Z)).card:ℝ) - (exactRawSample hC A X Z).card -
        rawShellVolume hC X Z) := by
  obtain ⟨B,hB,h⟩ := exactRawSample_uniform_volume_series hBW hA hC hS hP A
  obtain ⟨hb,hb'⟩ := pairVolumeExponent_bounds (K:=K)
  refine ⟨pairVolumeExponent K,B*(2^(pairVolumeExponent K)+1),2,hb,hb',by positivity,le_rfl,?_⟩
  intro X Z _ hz
  have hZ : 1≤Z := by linarith
  dsimp only [rawShellVolume]
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (h X (2*Z) (by linarith)) (h X Z hZ)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (zero_le_one.trans hZ)]
  ring

end SelmerRank.QuarticComparison

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Filter Asymptotics
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem exactRawCentral_count_series (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (a : IntegralContent K) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ sieveEta K/16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |((exactRawSample hC a X (X^(1+γ))).card:ℝ)-rawCentralConstant hC*X^(5/6:ℝ)| ≤
        C*X^(5/6-γ/24) := by
  let s := 1+sieveEta K/8
  have hs : 1 < s := by dsimp [s]; linarith [sieveEta_pos (K:=K)]
  obtain ⟨C₁,hC₁,h₁⟩ := rawExactCount_truncation_series hA hC hS hP hs
  obtain ⟨C₂,hC₂,h₂⟩ := rawTruncatedCount_error hBW hC hS hP a
  obtain ⟨C₃,C₄,hC₃,hC₄,h₃⟩ := signedVolumeSeries_approximation hC hS
    (by norm_num : (5/6:ℝ)≤11/12) (by norm_num : (11/12:ℝ)<1)
  let c := baseCovolume K
  have hc : 0 < c := baseCovolume_pos
  refine ⟨C₁+C₂+(C₃+C₄)/c,by positivity,?_⟩
  intro X hX
  let Z := X^(1+γ)
  let Y := Z^(sieveEta K)
  have hX0 := zero_lt_one.trans_le hX
  have hZ : 1 ≤ Z := Real.one_le_rpow hX (by linarith)
  have hY : 1 ≤ Y := Real.one_le_rpow hZ (sieveEta_pos (K:=K)).le
  let A := ((exactRawSample hC a X Z).card:ℝ)
  let T := ∑ i ∈ signedSieveCutoff K Y, (-1:ℝ)^(sieveIndexNegative i).card*rawIndexCount hC hS hP a i X Z
  let V := (∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z)/c
  let M := rawCentralConstant hC*X^(5/6:ℝ)
  let P := X^(5/6-γ/24)
  have hA : |A-T| ≤ C₁*P := by
    apply (h₁ a X Z Y (zero_lt_one.trans_le hZ) hY).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).1 hC₁
  have hT : |T-V| ≤ C₂*P := by
    apply (h₂ X Z Y hZ hY).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).2.1 hC₂
  have hV : |V-M| ≤ ((C₃+C₄)/c)*P := by
    have hh := h₃ X Z Y hX0 (zero_lt_one.trans_le hZ) hY
    have hVM : V-M = ((∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z)-
      normalizedCentralConstant hC*X^(5/6:ℝ))/c := by dsimp [V,M,c,rawCentralConstant]; ring
    rw [hVM,abs_div,abs_of_pos hc]
    apply (div_le_div_of_nonneg_right hh hc.le).trans
    rw [show ((C₃+C₄)/c)*P = (C₃*P+C₄*P)/c by ring]
    apply div_le_div_of_nonneg_right _ hc.le
    rw [mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).2.2.1 hC₃)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).2.2.2 hC₄)
  change |A-M| ≤ (C₁+C₂+(C₃+C₄)/c)*P
  rw [show A-M = (A-T)+((T-V)+(V-M)) by ring]
  calc
    _ ≤ |A-T|+(|T-V|+|V-M|) := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ C₁*P+(C₂*P+(C₃+C₄)/c*P) := add_le_add hA (add_le_add hT hV)
    _ = (C₁+C₂+(C₃+C₄)/c)*P := by ring

theorem actualCentralCountEstimate_series (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ sieveEta K/16) :
    CountEstimate (fun X => ((centralSample ((actualConductorData hC).family negative) h correctedHeight X (X^(1+γ))).card:ℝ))
      (centralCountConstant hC) (γ/24) 1 := by
  choose C hC0 hCount using fun c : ClassGroup (𝓞 K) => exactRawCentral_count_series hBW hA hC hS hP (chosenContent c) hγ hγ'
  let w := (Units.torsionOrder K:ℝ)
  have hw : 0 < w := by dsimp [w,Units.torsionOrder]; exact_mod_cast Nat.card_pos (α := Units.torsion K)
  let B := ∑ c, C c
  apply IsBigO.of_bound (2*B/w)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  let Z := X^(1+γ)
  let P := X^(5/6-γ/24)
  let A := ((centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).card:ℝ)
  let M := rawCentralConstant hC*X^(5/6:ℝ)
  let S := ∑ c : ClassGroup (𝓞 K), ((exactRawSample hC (chosenContent c) X Z).card:ℝ)
  have hsum : |S-(NumberField.classNumber K:ℝ)*M| ≤ B*P := by
    unfold S B
    have hm : (NumberField.classNumber K:ℝ)*M = ∑ _ : ClassGroup (𝓞 K), M := by
      simp [NumberField.classNumber]
    rw [hm,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => hCount c X hX)
  have he : 2*S = w*A := actualCentralCount_card_eq hC negative h X Z
  have hAeq : A = 2*S/w := (eq_div_iff hw.ne').mpr (by linarith)
  change |A-1*(centralCountConstant hC*X^(5/6:ℝ))| ≤ 2*B/w*|P|
  rw [one_mul,hAeq,centralCountConstant,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _)]
  have hh : 2*S/w - 2*(NumberField.classNumber K:ℝ)/w*rawCentralConstant hC*X^(5/6:ℝ) =
      (2/w)*(S-(NumberField.classNumber K:ℝ)*M) := by dsimp [M]; ring
  change |2*S/w-2*(NumberField.classNumber K:ℝ)/w*rawCentralConstant hC*X^(5/6:ℝ)| ≤ _
  rw [hh,abs_mul,abs_of_pos (div_pos (by norm_num) hw)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

theorem actualUnweightedDenominator_series (hBW : BarroeroWidmerInput) (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative)) :
    ∃ δ : ℝ, 0 < δ ∧ CountEstimate
      (fun X => ((sample ((actualConductorData hC).family negative) h X).card:ℝ))
        (centralCountConstant hC) δ 1 := by
  let γ := sieveEta K/16
  have hγ : 0 < γ := div_pos sieveEta_pos (by norm_num)
  exact actualDenominator_of_central_series hA hC negative (show 0 < γ/24 by positivity) hγ
    (sieveGamma_lt_quarter (K:=K) le_rfl) h
    (actualCentralCountEstimate_series hBW hA hC hS hP negative h hγ le_rfl)

end SelmerRank
