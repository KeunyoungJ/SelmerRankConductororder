import SelmerRank.QuarticCellArch
import SelmerRank.QuarticConductorTest

set_option autoImplicit false
noncomputable section
open NumberField Set
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

theorem quarticCellFiniteEvent_rational (a : IntegralContent K) (p : Pair K)
    (ha : contentIdeal p = (a.val : NFFractionalIdeal K)) :
    quarticExactContentLocalPair a p ha ∈ cellFiniteEvent R H Γ i ↔
      recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) ∧
        classRamifiedRecord R H Γ (pairClass p) = i.2.1 := by
  let r := quarticExactContentLocalPair a p ha
  have hp (v : FinitePrime K) : r v ∈ localGoodPair v := by
    unfold r quarticExactContentLocalPair
    apply (prescribedLocalPair_good_iff a 1 p v _).mpr
    simp [contentAt,FractionalIdeal.count_one]
  have hrec (v : FinitePrime K) :
      localRecordAt hC (twistSpecialPrimes H Γ) v (r v) =
        localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) v :=
    prescribedLocalPair_record hC a 1 p v _ rfl _
  have hr (v : FinitePrime K) (d : Kˣ) :
      localRootTestData R v d (r v) = localRootTestData R v d (classLocalPair v (pairClass p)) :=
    prescribedLocalPair_rootDatum R H a 1 p v d _
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext v
      rw [← hrec v]
      exact (h v (mem_univ v)).2.1.symm
    · funext d v
      have he := (h v.val (mem_univ v.val)).2.2 d v.property
      rw [hr] at he
      exact he
  · rintro ⟨h₁,h₂⟩ v _
    refine ⟨hp v, (hrec v).trans (congrFun h₁ v).symm, ?_⟩
    intro d hv
    rw [hr]
    exact congrFun (congrFun h₂ d) ⟨v,hv⟩

def quarticCellParameter (a : IntegralContent K) (X : ℝ) : ℝ :=
  (excessNorm a)^12 * (X*recordQuotientNorm i.1)

theorem quarticCellCutGraph_rational (a : IntegralContent K) (p : Pair K)
    (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (hr : regularClass (pairClass p) = true) (X : ℝ) (hX : 0 < X) :
    (quarticExactContentLocalPair a p ha ∈ cellFiniteEvent R H Γ i ∧
      quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),0)) ↔
      actualCellInside R H Γ i X (pairClass p) := by
  let E := pairClass p
  let N := (excessNorm a)^12
  let Q := recordQuotientNorm i.1
  have hN : 0 < N := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _
  have hQ : 0 < Q := recordQuotientNorm_pos i.1
  rw [quarticCellFiniteEvent_rational R H Γ i]
  have hp : archHeight p/N = correctedHeight E := by
    simpa [pairHeightAt,excessNorm,N,E,pairClass] using
      pairHeightAt_eq a 1 p (by simpa using ha)
  have hwidth (he : recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData E)) :
      archPairHeight (archPairOf p) * archRatio (archPairOf p) =
        N * (((actualConductorData hC).candidateNorm E:ℝ) * Q) := by
    calc
      _ = N * (correctedHeight E * classArchRatio E) := by
        rw [archPairHeight_pair, archRatio_pair, (div_eq_iff hN.ne').mp hp, ← classArchRatio_eq p]
        change (correctedHeight E * N) * classArchRatio E = _
        ring
      _ = _ := by
        rw [← conductor_height_identity hC E,
          recordQuotientNorm_class hC i.1 E (actualCell_quotient R H Γ i E he)]
  have hbound (he : recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData E)) :
      quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),0) ↔
        classArchSigns E = i.2.2.1 ∧
        ((actualConductorData hC).candidateNorm E:ℝ)/X ∈
          radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 := by
    simp only [quarticCellCutGraph, quarticCellParameter, ← classArchSigns_eq p, hwidth he,
      (cellRadialEndpoints_spec H Γ i).2.2.2, mem_Ico, le_div_iff₀ hX, div_lt_iff₀ hX]
    dsimp only [N,Q]
    rw [mul_left_comm (cellRadialEndpoints H Γ i).1, mul_left_comm (cellRadialEndpoints H Γ i).2,
      mul_le_mul_iff_right₀ hN, mul_lt_mul_iff_right₀ hN, ← mul_assoc, ← mul_assoc,
      mul_le_mul_iff_left₀ hQ, mul_lt_mul_iff_left₀ hQ]
  constructor
  · rintro ⟨⟨he,hb⟩,hg⟩
    obtain ⟨hs,hz⟩ := (hbound he).mp hg
    exact ⟨hX,hr,hs,hz,he,hb⟩
  · rintro ⟨_,_,hs,hz,he,hb⟩
    exact ⟨⟨he,hb⟩,(hbound he).mpr ⟨hs,hz⟩⟩

end SelmerRank.QuarticPoint
