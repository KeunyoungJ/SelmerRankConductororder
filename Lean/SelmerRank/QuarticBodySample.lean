import SelmerRank.QuarticBodyIntegral

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (hC : LocalConductorInput K) (a : IntegralContent K) (X Z : ℝ)

def quarticBodySample : Finset (Pair K) :=
  (exactRawSample hC a X (2*Z) \ exactRawSample hC a X Z).filter
    (fun p => ¬ rationalTorsionException 2 (pairClass p))

theorem quarticBodySample_mem (p : Pair K) :
    p ∈ quarticBodySample hC a X Z ↔
      contentIdeal p = (a.val : NFFractionalIdeal K) ∧ quarticShellSlice a Z (archPairOf p) ∧
      ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X ∧
        ¬ rationalTorsionException 2 (pairClass p) := by
  have e (hc : contentIdeal p = (a.val : NFFractionalIdeal K)) :
      archPairHeight (archPairOf p) / (excessNorm a)^12 = correctedHeight (pairClass p) := by
    have he := pairHeightAt_eq a 1 p (by simpa using hc)
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at he
    rw [archPairHeight_pair]
    exact he
  rw [quarticBodySample,Finset.mem_filter,Finset.mem_sdiff,exactRawSample_mem,
    exactRawSample_mem,quarticShellSlice_iff]
  constructor
  · rintro ⟨⟨⟨ha,hb,hu,hc,hh,hX⟩,hl⟩,ht⟩
    rw [e hc]
    exact ⟨hc,⟨⟨archRegular_pair p ha hb,(archUnitRegion_pair p).mpr hu⟩,
      le_of_not_gt (fun h => hl ⟨ha,hb,hu,hc,h,hX⟩),hh⟩,hX,ht⟩
  · rintro ⟨hc,⟨⟨hr,hu⟩,hl,hh⟩,hX,ht⟩
    rw [e hc] at hl hh
    let v : InfinitePlace K := Classical.choice inferInstance
    have hv := hr v
    simp only [archPairOf,NumberField.mixedEmbedding.normAtPlace_apply] at hv
    exact ⟨⟨⟨InfinitePlace.pos_iff.mp hv.1,InfinitePlace.pos_iff.mp hv.2.1,
      (archUnitRegion_pair p).mp hu,hc,hh,hX⟩,
      fun h => (not_lt_of_ge hl) h.2.2.2.2.1⟩,ht⟩

theorem quarticBodySample_sum (hZ : 0 < Z) (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) :
    arithmeticOrbitShell hC U c X Z =
      ∑ p ∈ quarticBodySample hC (chosenContent c) X Z, U X (pairClass p) * arithmeticOrbitCount p := by
  have hs : exactRawSample hC (chosenContent c) X Z ⊆ exactRawSample hC (chosenContent c) X (2*Z) := by
    intro p hp
    rw [exactRawSample_mem] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1.trans (by linarith),hp.2.2.2.2.2⟩
  let f (p : Pair K) := if rationalTorsionException 2 (pairClass p) then 0
    else U X (pairClass p) * arithmeticOrbitCount p
  unfold arithmeticOrbitShell
  dsimp only
  rw [←Finset.sum_sdiff (f:=f) hs,add_sub_cancel_right,quarticBodySample,Finset.sum_filter]
  simp [f]

def quarticBodyFactor (U : IsoClass K → ℝ) (f : BinaryQuartic K) : ℝ :=
  if hn : f.nonsingular then
    let E := pairClass (quarticNormalizedPair f hn)
    if ((actualConductorData hC).candidateNorm E : ℝ) < X ∧
      ¬ rationalTorsionException 2 E ∧ ¬ f.projectiveRoots.Nonempty then U E else 0
  else 0

/-- The finite product enforces the content and finite solubility.
The section enforces the archimedean slice and infinite solubility. -/
theorem quarticBodyTerm_sample (hZ : 0 < Z) (q : QuarticAdelicClass K)
    (g : QuarticArchGroup K) (U : IsoClass K → ℝ) (x : QuarticBodyPoint q) :
    quarticBodyTerm a Z hZ q g (quarticBodySample hC a X Z) (U ∘ pairClass) x =
      ENNReal.ofReal (quarticBodyFactor hC X U x.val) *
        (ENNReal.ofReal (quarticFullVectorWeight a (quarticBodyVector q x)) *
          ENNReal.ofReal (quarticBodyArchWeight a Z hZ g x.val)) := by
  unfold quarticBodyTerm
  by_cases hv : quarticFullVectorWeight a (quarticBodyVector q x) = 0
  · simp [hv]
  by_cases hw : quarticBodyArchWeight a Z hZ g x.val = 0
  · simp [hw]
  obtain ⟨hp,hn,_⟩ := quarticBodyArchWeight_support hw
  have hc := (quarticBodyVector_weight_ne_zero q x a hn hv).1
  have hs : quarticShellSlice a Z (archPairOf (quarticNormalizedPair x.val hn)) := hp
  simp only [quarticBodyGate,quarticBodyFactor,dite_eq_left hn,quarticBodySample_mem,
    hc,hs,true_and,and_assoc,Function.comp_apply]

end SelmerRank.QuarticPoint
