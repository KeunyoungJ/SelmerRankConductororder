import SelmerRank.RawResidueCount
import SelmerRank.SignedVolumeSeries
import SelmerRank.ArchLatticeError

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped NumberField Classical ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def baseCovolume (K : Type) [Field K] [NumberField K] : ℝ :=
  (ZLattice.covolume (mixedEmbedding.integerLattice K))^2

theorem baseCovolume_pos : 0 < baseCovolume K :=
  pow_pos integerLattice_covolume_pos _

theorem rawIndexDiscrepancy (hBW : BarroeroWidmerInput)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : LocalExponentList K) (X Z : ℝ), 1 ≤ Z →
      |rawIndexCount hC hS hP a i X Z -
        signedSieveWeight hC 0 i * volume.real (archConductorCut (K := K) Z
          (X*excessNorm (signedPositiveIdeal i)))/baseCovolume K| ≤
          C*Z^(5/6-latticeSaving K)*(excessNorm (sieveModulus hC hS hP i))^2 := by
  obtain ⟨C,hC0,hBW'⟩ := archLatticeDiscrepancy hBW a
  let e := 5/6-latticeSaving K
  have ha : 1 ≤ excessNorm a := excessNorm_one_le a
  have ha0 : 0 < excessNorm a := zero_lt_one.trans_le ha
  refine ⟨C*((excessNorm a)^12)^e,by positivity,?_⟩
  intro i X Z hZ
  let m := sieveModulus hC hS hP i
  let W := X*excessNorm (signedPositiveIdeal i)
  let R := sieveResidueTuples hC hS hP i
  have hm : 0 < excessNorm m := zero_lt_one.trans_le (excessNorm_one_le m)
  let V := volume.real (archConductorCut (K := K) Z W)
  let Q := V/((excessNorm m)^2*baseCovolume K)
  have hres (r : SieveResidueTuple hC hS hP i) :
      |((rawResidueSet hC hS hP a i r Z W).card:ℝ)-Q| ≤ C*((excessNorm a)^12)^e*Z^e := by
    obtain ⟨t,he⟩ := residueLatticeSet_card hC hS hP a i r ((excessNorm a)^12*Z) ((excessNorm a)^12*W)
    have h := hBW' ((excessNorm a)^12*Z) ((excessNorm a)^12*W) t m
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hZ)
    unfold latticeDiscrepancy at h
    rw [archLatticeFamily_volume,archVolume_normalization,Real.mul_rpow (by positivity) (zero_le_one.trans hZ)] at h
    rw [rawResidueSet_card,he]
    change _ ≤ C*((excessNorm a)^12)^e*Z^e
    simpa only [Set.mem_ofPred_eq,Q,baseCovolume,V,e,m,mul_assoc] using h
  have hmain : (R.card:ℝ)*Q = signedSieveWeight hC 0 i*V/baseCovolume K := by
    rw [sieveResidueTuples_card]
    unfold Q baseCovolume
    change (excessNorm m)^2*signedSieveWeight hC 0 i*(V/((excessNorm m)^2*(ZLattice.covolume
      (mixedEmbedding.integerLattice K))^2)) = _
    field_simp [hm.ne',(integerLattice_covolume_pos (K:=K)).ne']
  have hcard : (R.card:ℝ) ≤ (excessNorm m)^2 := by
    rw [sieveResidueTuples_card]
    exact mul_le_of_le_one_right (by positivity) (signedSieveWeight_zero_le_one hC hS i)
  change |(∑ r ∈ R, ((rawResidueSet hC hS hP a i r Z W).card:ℝ))-
    signedSieveWeight hC 0 i*V/baseCovolume K| ≤ _
  rw [← hmain,← show (∑ _ ∈ R, Q) = (R.card:ℝ)*Q by simp,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ R, C*((excessNorm a)^12)^e*Z^e :=
      Finset.sum_le_sum fun r _ => hres r
    _ = (C*((excessNorm a)^12)^e*Z^e)*(R.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

theorem rawTruncatedCount_error (hBW : BarroeroWidmerInput)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z Y : ℝ, 1 ≤ Z → 1 ≤ Y →
      |(∑ i ∈ signedSieveCutoff K Y, (-1:ℝ)^(sieveIndexNegative i).card*rawIndexCount hC hS hP a i X Z) -
        (∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z)/baseCovolume K| ≤
        C*Z^(5/6-latticeSaving K)*Y^16 := by
  obtain ⟨C,hC0,h⟩ := rawIndexDiscrepancy hBW hC hS hP a
  obtain ⟨B,hB,hcount⟩ := signedSieveCutoff_card (K := K)
  let M := ∏ v ∈ wildPlaces K, primeNorm v^(sievePrecisionOffset hC hS hP v)
  have hM : 0 ≤ M := Finset.prod_nonneg fun v _ => pow_nonneg (primeNorm_pos v).le _
  refine ⟨C*B*M^2,by positivity,?_⟩
  intro X Z Y hZ hY
  let S := signedSieveCutoff K Y
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let he := 5/6-latticeSaving K
  calc
    _ ≤ ∑ i ∈ S, C*Z^he*(excessNorm (sieveModulus hC hS hP i))^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [signedVolumeTerm,signedHaarCoefficient_zero_eq,mul_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_pow]
      norm_num
      exact h i X Z hZ
    _ ≤ ∑ i ∈ S, C*Z^he*(M*Y^7)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hn := sieveModulus_norm hC hS hP i
      have hn' := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (signedSieveNorm_one_le i)) ((mem_signedSieveCutoff Y i).mp hi) 7) hM
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (excessNorm_one_le _)) (hn.trans hn') 2) (by positivity)
    _ = (C*Z^he*(M*Y^7)^2)*(S.card:ℝ) := by simp [mul_comm]
    _ ≤ (C*Z^he*(M*Y^7)^2)*(B*Y^2) := mul_le_mul_of_nonneg_left (hcount Y hY) (by positivity)
    _ = _ := by dsimp [he]; ring

end SelmerRank
