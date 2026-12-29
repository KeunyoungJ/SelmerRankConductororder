import SelmerRank.PositiveSieveIndex

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def positiveIndexMass (hC : LocalConductorInput K) (a : PositiveSieveIndex K) : ℝ :=
  positiveHaarCoeff hC a*(∏' v : FinitePrime K, (if v ∈ a.val.1 then 1 else localDensity hC v 0))

theorem negativeHaar_disjoint_sum (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (S : Finset (FinitePrime K)) :
    (∑' J : {J : Finset (FinitePrime K) // Disjoint S J}, negativeHaar hC S J.val) =
      ∏' v : FinitePrime K, (if v ∈ S then 1 else localDensity hC v 0) := by
  rw [← (negativeHaar_hasSum hC hS S).tsum_eq]
  change (∑' J : ↑({J : Finset (FinitePrime K) | Disjoint S J} : Set (Finset (FinitePrime K))), negativeHaar hC S J.val) = _
  rw [tsum_subtype]
  apply tsum_congr
  intro J
  by_cases hJ : Disjoint S J <;> simp [Set.indicator,negativeHaar,hJ]

theorem signedVolumeTerm_join (hC : LocalConductorInput K) (a : PositiveSieveIndex K)
    (J : Finset (FinitePrime K)) (hJ : Disjoint a.val.1 J) (X Z : ℝ) :
    signedVolumeTerm hC (signedJoin a J) X Z =
      (positiveHaarCoeff hC a*volume.real (archConductorCut (K:=K) Z (X*positiveQuotientNorm a)))*negativeHaar hC a.val.1 J := by
  rw [signedVolumeTerm,signedJoin_coefficient hC a J hJ,signedJoin_norm]
  ring

theorem rawPairVolume_positive_series (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (X Z : ℝ) (hZ : 0 < Z) :
    rawPairVolume hC X Z =
      (∑' a : PositiveSieveIndex K, positiveIndexMass hC a*volume.real
        (archConductorCut (K:=K) Z (X*positiveQuotientNorm a)))/baseCovolume K := by
  unfold rawPairVolume
  congr 1
  let f := fun a => signedVolumeTerm hC a X Z
  have hs := signedVolumeSeries_summable hC hS X Z hZ
  have hs' := hs.comp_injective (signedSieveSplit (K:=K)).symm.injective
  change Summable (fun a : Σ a : PositiveSieveIndex K, {J : Finset (FinitePrime K) // Disjoint a.val.1 J} =>
    signedVolumeTerm hC (signedJoin a.1 a.2.val) X Z) at hs'
  rw [← (signedSieveSplit (K:=K)).symm.tsum_eq f]
  change (∑' a : Σ a : PositiveSieveIndex K, {J : Finset (FinitePrime K) // Disjoint a.val.1 J},
    signedVolumeTerm hC (signedJoin a.1 a.2.val) X Z) = _
  rw [hs'.tsum_sigma' (fun a => hs'.comp_injective (fun _ _ h => Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq))]
  apply tsum_congr
  intro a
  simp_rw [signedVolumeTerm_join hC a _ (Subtype.property _) X Z]
  rw [tsum_mul_left,negativeHaar_disjoint_sum hC hS,positiveIndexMass]
  ring

end SelmerRank
