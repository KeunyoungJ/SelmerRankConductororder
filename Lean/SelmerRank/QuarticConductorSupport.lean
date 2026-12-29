import SelmerRank.QuarticConductorLabels

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (hC : LocalConductorInput K)

theorem quarticRecordGood_weight (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (hw : quarticFullVectorWeight a y ≠ 0) (v : FinitePrime K) :
    quarticRecordPlaceWeight a y v ≠ 0 := by
  let S := quarticWeightExceptionalPlaces a
  let A := quarticDeltaStarData.activePrimes S y
  by_cases hv : v ∈ S ∪ A
  · rw [quarticFullVectorWeight_eq_active a y hy.1 hy.2] at hw
    exact fun hz => hw (Finset.prod_eq_zero hv hz)
  have hs : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
  obtain ⟨hsmall,hcontent⟩ := quarticWeightExceptionalPlaces_outside a v hs
  have hν : localNatOrder v (quarticDeltaStarData.eval (y v)) ≤ 1 := by
    by_contra! h
    exact hv (Finset.mem_union_right _
      ((quarticDeltaStarData.activePrimes_mem S y hy.2 v).mpr
        ⟨(localResidueIdeal_iff v 2 _).mpr (.inr h),hs⟩))
  exact (quarticVectorPlaceWeight_good v a hsmall hcontent _ (hy.1 v) hν).trans_ne one_ne_zero

theorem quarticConductorPair_good (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (hw : quarticFullVectorWeight a y ≠ 0) :
    ∃ p : FiniteLocalSpace K, (∀ v, p v ∈ localGoodPair v) ∧
      quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast p := by
  choose p hp he using fun v => quarticConductorPair_exists a v (y v) (hy.1 v)
    (quarticRecordGood_weight a y hy hw v)
  exact ⟨p,hp,funext he⟩

theorem quarticConductorPair_unselected (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (p : FiniteLocalSpace K) (hp : ∀ v, p v ∈ localGoodPair v)
    (he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast p) :
    let S := quarticWeightExceptionalPlaces a
    let A := quarticDeltaStarData.activePrimes S y
    ∀ v ∉ S ∪ A, localQuotientVector hC p v = 0 := by
  intro S A v hv
  have hs : v ∉ S := fun ht => hv (Finset.mem_union_left _ ht)
  have h6 : (6:𝓞 K) ∉ v.asIdeal := fun ht =>
    (quarticWeightExceptionalPlaces_outside a v hs).1 (.inl ht)
  apply quarticConductorPair_low a v hC (x:=y v) (congrFun he v) (hy.1 v) (hp v) h6
  by_contra! hν
  exact hv (Finset.mem_union_right _ ((quarticDeltaStarData.activePrimes_mem S y hy.2 v).mpr
    ⟨(localResidueIdeal_iff v 2 _).mpr (.inr hν),hs⟩))

theorem quarticConductorPair_index (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (hw : quarticFullVectorWeight a y ≠ 0) :
    ∃ p : FiniteLocalSpace K, ∃ i : PositiveSieveIndex K,
      quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast p ∧
      p ∈ quotientIndexEvent hC i := by
  obtain ⟨p,hp,he⟩ := quarticConductorPair_good a y hy hw
  let S := quarticWeightExceptionalPlaces a
  let A := quarticDeltaStarData.activePrimes S y
  have hf : {v | localQuotientVector hC p v ≠ 0}.Finite := by
    apply (S ∪ A).finite_toSet.subset
    intro v hv
    by_contra hn
    exact hv (quarticConductorPair_unselected a hC y hy p hp he v hn)
  obtain ⟨i,hi⟩ := quotientVector_hasIndex hC p hf
  exact ⟨p,i,he,(quotientIndexEvent_iff hC i p).mpr ⟨hp,hi⟩⟩

theorem quarticConductorPair_finiteMap (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (hn : x.val.nonsingular) (v : FinitePrime K) :
    quarticFinitePairMap (quarticBodyVector q x) v =
      ![algebraMap K (LocalField v) x.val.normalizedA,algebraMap K (LocalField v) x.val.normalizedB] := by
  let p := quarticNormalizedPair x.val hn
  let f : Fiber p := ⟨x.val,rfl,rfl,hn⟩
  obtain ⟨hA,hB⟩ := local_arrival_invariants v p f (quarticAdelicNormalizedBeta q v)
  rw [quarticFinitePairMap,quarticLocalVectorPair,quarticBodyVector_model,quarticNormalizedInvariantPair]
  exact congrArg₂ (fun m n => ![m,n]) hA hB

variable (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) (c : ℕ)
    (hc : quarticConductorPrecision a hC hS hP ≤ c)
include hc

theorem quarticConductorParameter_index (X : ℝ) (y : AdelicVectors K 5)
    (hy : quarticRecordGood y) (p : FiniteLocalSpace K) (i : PositiveSieveIndex K)
    (he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast p)
    (hi : p ∈ quotientIndexEvent hC i) :
    let S := quarticWeightExceptionalPlaces a
    let A := quarticDeltaStarData.activePrimes S y
    quarticConductorParameter a hC c X (quarticBodyLabels c y (S ∪ A)) =
      (excessNorm a)^12 * (X * positiveQuotientNorm i) := by
  intro S A
  obtain ⟨hp,hp'⟩ := (quotientIndexEvent_iff hC i p).mp hi
  have hb := quarticConductorNorm_full a hC c hS hP hc y hy p hp he
  dsimp only at hb
  rw [quarticConductorParameter,hb,positiveQuotientNorm_orderProduct,hp']

end SelmerRank.QuarticPoint
