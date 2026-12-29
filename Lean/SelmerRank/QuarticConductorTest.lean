import SelmerRank.QuarticConductorSupport
import SelmerRank.QuarticShellConductorCut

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

def quarticConductorAux (p : ArchPair K) (y : AdelicVectors K 5) (J : Finset (FinitePrime K)) : ℝ :=
  quarticBodyAux c quarticConductorCutGraph (fun _ => 1) (quarticConductorParameter a hC c X) p y J

def quarticConductorFull (p : ArchPair K) (y : AdelicVectors K 5) : ℝ :=
  quarticBodyFullAux a c quarticConductorCutGraph (fun _ => 1)
    (quarticConductorParameter a hC c X) y p

include hc

theorem quarticConductorFull_index (p : ArchPair K) (y : AdelicVectors K 5)
    (hy : quarticRecordGood y) (r : FiniteLocalSpace K) (i : PositiveSieveIndex K)
    (he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast r)
    (hi : r ∈ quotientIndexEvent hC i) :
    quarticConductorFull a hC c X p y =
      if archPairHeight p * archRatio p < (excessNorm a)^12 * (X * positiveQuotientNorm i)
      then 1 else 0 := by
  have h := quarticConductorParameter_index a hC hS hP c hc X y hy r i he hi
  dsimp only at h
  simp only [quarticConductorFull,quarticBodyFullAux,quarticDefaultRecordPrimeSet,quarticBodyAux,h,
    quarticConductorCutGraph,exists_const]

/-- The untruncated predicate on the genuine rational lattice is the
strict conductor cut, including for globally exceptional quartics. -/
theorem quarticConductorFull_rational (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (hn : x.val.nonsingular)
    (ha : contentIdeal (quarticNormalizedPair x.val hn) = (a.val : NFFractionalIdeal K)) :
    quarticConductorFull a hC c X (quarticBodyPair x.val) (quarticBodyVector q x) =
      if ((actualConductorData hC).candidateNorm (pairClass (quarticNormalizedPair x.val hn)) : ℝ) < X
      then 1 else 0 := by
  let p := quarticNormalizedPair x.val hn
  let y := quarticBodyVector q x
  let r := quarticExactContentLocalPair a p ha
  have he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast r := by
    rw [show quarticFinitePairMap y = quarticPairCompletion p from
      funext (quarticConductorPair_finiteMap q x hn)]
    exact quarticNormalizeFinitePair_rational a p ha
  obtain ⟨i,hi,hN⟩ := quarticExactContentLocalPair_index hC a p ha
  have h := quarticConductorParameter_index a hC hS hP c hc X y
    (quarticBodyVector_record q x hn) r i he hi
  dsimp only at h
  change quarticConductorFull a hC c X (archPairOf p) y = _
  simp only [quarticConductorFull,quarticBodyFullAux,quarticDefaultRecordPrimeSet,quarticBodyAux,h,
    quarticConductorCutGraph_pair_iff hC a p ha i hN X]
  rfl

theorem quarticBodyTestMatches_conductor (Z : ℝ) (hZ : 0 < Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    quarticBodyTestMatches a c quarticConductorCutGraph (fun _ => 1)
      (quarticConductorParameter a hC c X) hC X (fun _ => 1) Z hZ q g := by
  intro x _ hw _ hn
  exact quarticConductorFull_rational a hC hS hP c hc X q x hn
    (quarticBodyVector_weight_ne_zero q x a hn hw).1

theorem quarticConductorFull_rational_weighted (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (hn : x.val.nonsingular) :
    quarticBodyFull a c quarticConductorCutGraph (fun _ => 1)
      (quarticConductorParameter a hC c X) q x =
      if ((actualConductorData hC).candidateNorm (pairClass (quarticNormalizedPair x.val hn)) : ℝ) < X
      then quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val)
      else 0 := by
  change quarticFullVectorWeight a (quarticBodyVector q x) *
    quarticConductorFull a hC c X (quarticBodyPair x.val) (quarticBodyVector q x) = _
  rw [←quarticBodyVector_weight]
  by_cases hw : quarticFullVectorWeight a (quarticBodyVector q x) = 0
  · simp [hw]
  rw [quarticConductorFull_rational a hC hS hP c hc X q x hn
    (quarticBodyVector_weight_ne_zero q x a hn hw).1]
  split <;> simp

end SelmerRank.QuarticPoint
