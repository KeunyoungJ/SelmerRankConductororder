import SelmerRank.QuarticConductorTest

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) (c : ℕ)
    (hc : quarticConductorPrecision a hC hS hP ≤ c) (X : ℝ)

/-- The partial conductor test imposes conditions exclusively at the recorded
places. Even the placeholder for the primitive pair is unrestricted elsewhere. -/
def quarticConductorSelectedTest (p : ArchPair K) (y : AdelicVectors K 5)
    (J : Finset (FinitePrime K)) : Prop :=
  ∃ r : FiniteLocalSpace K, (∀ v ∈ J, r v ∈ localGoodPair v ∧ quarticConductorPair a v (y v) (r v)) ∧
    archPairHeight p * archRatio p < (excessNorm a)^12 * (X * ∏ v ∈ J, primeNorm v ^
      localQuotientOrder hC v (r v))

include hc

theorem quarticConductorAux_selected (p : ArchPair K) (y : AdelicVectors K 5)
    (J : Finset (FinitePrime K))
    (h : ∀ v ∈ J, quarticDeltaStarData.eval (y v) ≠ 0 ∧ quarticRecordPlaceWeight a y v ≠ 0) :
    quarticConductorAux a hC c X p y J =
      if quarticConductorSelectedTest a hC X p y J then 1 else 0 := by
  have he (r : FiniteLocalSpace K)
      (hr : ∀ v ∈ J, r v ∈ localGoodPair v ∧ quarticConductorPair a v (y v) (r v)) :
      quarticConductorNorm a hC c (quarticBodyLabels c y J) =
        ∏ v ∈ J, primeNorm v ^ localQuotientOrder hC v (r v) :=
    quarticConductorNorm_selected a hC c hS hP hc y J r fun v hv => ⟨(h v hv).1,hr v hv⟩
  have hh : (archPairHeight p * archRatio p <
        (excessNorm a)^12 * (X * quarticConductorNorm a hC c (quarticBodyLabels c y J))) ↔
      quarticConductorSelectedTest a hC X p y J := by
    constructor
    · intro hcut
      have hl (v : FinitePrime K) :
          ∃ b : LocalIntegers v × LocalIntegers v,
            v ∈ J → b ∈ localGoodPair v ∧ quarticConductorPair a v (y v) b := by
        by_cases hv : v ∈ J
        · obtain ⟨b,hb⟩ := quarticConductorPair_exists a v _ (h v hv).1 (h v hv).2
          exact ⟨b,fun _ => hb⟩
        · exact ⟨0,fun hv' => (hv hv').elim⟩
      choose r hr using hl
      exact ⟨r,hr,by rwa [←he r hr]⟩
    · rintro ⟨r,hr,hcut⟩
      rwa [he r hr]
  simp only [quarticConductorAux,quarticBodyAux,quarticConductorCutGraph,quarticConductorParameter,
    exists_const,hh]

/-- No local solubility assertion at an unrecorded place enters this identity.
Any impossible selected label has zero contribution from the selected weight. -/
theorem quarticConductorSigned_selected (p : ArchPair K) (y : AdelicVectors K 5)
    (S J : Finset (FinitePrime K))
    (hn : ∀ v ∈ S ∪ J, quarticDeltaStarData.eval (y v) ≠ 0) :
    signedRecordWeight S (quarticRecordPlaceWeight a) (quarticConductorAux a hC c X p) y J =
      (∏ v ∈ S, quarticRecordPlaceWeight a y v) * (∏ v ∈ J, quarticRecordPlaceWeight a y v) *
        (if quarticConductorSelectedTest a hC X p y (S ∪ J) then 1 else 0) := by
  unfold signedRecordWeight
  by_cases hw : ∀ v ∈ S ∪ J, quarticRecordPlaceWeight a y v ≠ 0
  · rw [quarticConductorAux_selected a hC hS hP c hc X p y (S ∪ J)
      (fun v hv => ⟨hn v hv,hw v hv⟩)]
  · push Not at hw
    obtain ⟨v,hv,hw⟩ := hw
    rcases Finset.mem_union.mp hv with hv|hv <;> rw [Finset.prod_eq_zero hv hw] <;> simp

theorem quarticConductorSigned_truncation (p : ArchPair K) (y : AdelicVectors K 5)
    (hy : quarticRecordGood y) (S : Finset (FinitePrime K)) (Y : ℝ) :
    quarticDeltaStarData.truncatedWeight S Y
      (signedRecordWeight S (quarticRecordPlaceWeight a) (quarticConductorAux a hC c X p)) y =
    ∑ T ∈ ((quarticDeltaStarData.activePrimes S y).powerset).filter
        (fun T => ((quarticDeltaStarData.selectedIdeal S y T).val.absNorm:ℝ) ≤ Y),
      ∑ J ∈ T.powerset, (-1:ℝ)^(T \ J).card *
        ((∏ v ∈ S, quarticRecordPlaceWeight a y v) * (∏ v ∈ J, quarticRecordPlaceWeight a y v) *
          (if quarticConductorSelectedTest a hC X p y (S ∪ J) then 1 else 0)) := by
  rw [truncatedWeight]
  apply Finset.sum_congr rfl
  intro T _
  unfold recordDifference
  apply Finset.sum_congr rfl
  intro J _
  rw [quarticConductorSigned_selected a hC hS hP c hc X p y S J (fun v _ => hy.1 v)]

end SelmerRank.QuarticPoint
