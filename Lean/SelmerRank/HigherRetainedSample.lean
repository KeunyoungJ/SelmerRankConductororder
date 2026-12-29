import SelmerRank.HigherBodyShell
import SelmerRank.QuarticBodySample

/-! The projected shell and its strict cutoff for retained pairs at
either level. The torsion condition here uses the actual level. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField NumberField.InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open HomogeneousDiscriminant QuarticDescent QuarticPoint
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
  (c : ClassGroup (𝓞 K)) (X Z : ℝ)

theorem pairs_mem (p : Pair K) :
    p ∈ pairs hC c X Z ↔
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) ∧
        quarticShellSlice (chosenContent c) Z (archPairOf p) ∧
        ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X := by
  set a := chosenContent c
  have e (hc : contentIdeal p = (a.val : NFFractionalIdeal K)) :
      archPairHeight (archPairOf p) / (excessNorm a)^12 = correctedHeight (pairClass p) := by
    have he := pairHeightAt_eq a 1 p (by simpa using hc)
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at he
    rw [archPairHeight_pair]
    exact he
  rw [pairs,Finset.mem_sdiff,exactRawSample_mem,
    exactRawSample_mem,quarticShellSlice_iff]
  constructor
  · rintro ⟨⟨ha,hb,hu,hc,hh,hX⟩,hl⟩
    rw [e hc]
    exact ⟨hc,⟨⟨archRegular_pair p ha hb,(archUnitRegion_pair p).mpr hu⟩,
      le_of_not_gt (fun h => hl ⟨ha,hb,hu,hc,h,hX⟩),hh⟩,hX⟩
  · rintro ⟨hc,⟨⟨hr,hu⟩,hl,hh⟩,hX⟩
    rw [e hc] at hl hh
    let v : InfinitePlace K := Classical.choice inferInstance
    have hv := hr v
    simp only [archPairOf,NumberField.mixedEmbedding.normAtPlace_apply] at hv
    exact ⟨⟨InfinitePlace.pos_iff.mp hv.1,InfinitePlace.pos_iff.mp hv.2.1,
      (archUnitRegion_pair p).mp hu,hc,hh,hX⟩,
      fun h => (not_lt_of_ge hl) h.2.2.2.2.1⟩

theorem retained_sample (m : ℕ) (U : ℝ → IsoClass K → ℝ) (S : Finset (FinitePrime K)) (b : ℝ)
    (i : Retained hC m U c S b X Z) :
    quarticShellSlice (chosenContent c) Z (archPairOf i.1.val) ∧
      ((actualConductorData hC).candidateNorm (pairClass i.1.val) : ℝ) < X ∧
      U X (pairClass i.1.val) = 1 := by
  obtain ⟨hp,hu⟩ := Finset.mem_filter.mp (kept_mem hC m U c S b X Z i).1
  exact ⟨(pairs_mem hC c X Z _).mp hp |>.2.1,(pairs_mem hC c X Z _).mp hp |>.2.2,hu⟩

end SelmerRank.HigherSiegel
