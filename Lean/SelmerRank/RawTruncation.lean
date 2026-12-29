import SelmerRank.RawResidueCount

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawTruncatedCount_reindex (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (X Z Y : ℝ) :
    (∑ p ∈ rawPairs a Z, pairSieveTruncated hC (pairClass p) (excessContent a p) Y
      (fun I => ind (pairHeightAt a p*archDiscriminantRatio p < X*sievePositiveNorm hC (pairClass p) I))) =
      ∑ i ∈ signedSieveCutoff K Y, (-1:ℝ)^(sieveIndexNegative i).card*rawIndexCount hC hS hP a i X Z := by
  simp_rw [pairSieveTruncated_fixed_index]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rawIndexCount_card,Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : sieveIndexCompatible hC (pairClass p) (excessContent a p) i
  · rw [ite_eq_left h,sievePositiveNorm_index hC _ _ _ h]
    simp [h,ind]
  · simp [h]

theorem rawExactCount_truncation (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (X Z Y : ℝ), 0 < Z → 1 ≤ Y →
      |((exactRawSample hC a X Z).card:ℝ)-
        ∑ i ∈ signedSieveCutoff K Y, (-1:ℝ)^(sieveIndexNegative i).card*rawIndexCount hC hS hP a i X Z| ≤
        C*Z^(s-1/6)/Y^(1/2:ℝ) := by
  obtain ⟨C,hC0,h⟩ := rawPairSieve_error hA hC hs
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
