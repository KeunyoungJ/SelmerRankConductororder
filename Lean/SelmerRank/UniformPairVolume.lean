import SelmerRank.UnweightedCentralCount

/-! Keeping the signed volume at both cutoffs preserves uniformity in X.
There is no replacement of the height cutoff by the full radial integral. -/

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawPairVolume (hC : LocalConductorInput K) (X Z : ℝ) : ℝ :=
  (∑' i, signedVolumeTerm hC i X Z) / baseCovolume K

theorem rawPairVolume_scale (hC : LocalConductorInput K) (X Z t : ℝ) (ht : 0 < t) :
    rawPairVolume hC (t*X) (t*Z) = t^(5/6:ℝ)*rawPairVolume hC X Z := by
  unfold rawPairVolume
  rw [← mul_div_assoc,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  unfold signedVolumeTerm
  rw [mul_assoc t,Measure.real_def,archConductorCut_scale _ _ _ ht,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),Measure.real_def]
  ring

def pairVolumeExponent (K : Type) [Field K] [NumberField K] : ℝ :=
  5/6 - 3*sieveEta K/8

theorem pairVolumeExponent_bounds :
    0 < pairVolumeExponent K ∧ pairVolumeExponent K < 5/6 := by
  unfold pairVolumeExponent
  constructor <;> linarith [sieveEta_pos (K:=K),sieveEta_le (K:=K)]

private theorem uniform_pair_errors {Z : ℝ} (hZ : 1 ≤ Z) :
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

set_option maxHeartbeats 1200000 in
theorem exactRawSample_uniform_volume (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (a : IntegralContent K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 1 ≤ Z →
      |((exactRawSample hC a X Z).card:ℝ) - rawPairVolume hC X Z| ≤ B*Z^(pairVolumeExponent K) := by
  obtain ⟨C,hC₀,h₁⟩ := rawExactCount_truncation hA hC hS hP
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
  obtain ⟨e₁,e₂,e₃⟩ := uniform_pair_errors (K:=K) hZ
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
