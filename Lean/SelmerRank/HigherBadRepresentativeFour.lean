import SelmerRank.HigherBadAverage
import SelmerRank.HigherArchExactCard
import SelmerRank.HigherBadEstimateFour

/-! Extend the representatives to labels which are not in the sign
of the given pair. The covering witnesses use only compatible labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]

def badRepresentativeFour (h : BranchFour K → QuadricWeilBeta.Arch K) (s : BranchFour K) (p : Pair K) :=
  if mixedPair (archPairOf p) ∈ tupleBase s.1 then
    h s • sectionAt (sectionsFour s.1 s.2) (archPairOf p)
  else
    let σ := tupleLabel (mixedPair (archPairOf p))
    sectionAt (sectionsFour σ (fun v => ⟨false,by simp [archLabelAllowed]⟩)) (archPairOf p)

theorem bad_representative_four (h : BranchFour K → QuadricWeilBeta.Arch K)
    (s : BranchFour K) (p : Pair K) (hp : archRegular (archPairOf p)) :
    ∃ σ : ArchSectionLabels K, Nat.card (stabilizer (QuadricWeilBeta.Arch K)
      (badRepresentativeFour h s p)) = branchCount σ := by
  unfold badRepresentativeFour
  split
  · rename_i hx
    exact ⟨s.1,(section_stabilizer _ _).trans (quadric_section_card_exact _ _ hx _)⟩
  · exact ⟨_,quadric_section_card_exact _ _ ((tupleBase_iff _ _).mpr ⟨mixedPair_regular hp,rfl⟩) _⟩

theorem bad_representative_bound_four (h : BranchFour K → QuadricWeilBeta.Arch K)
    (s : BranchFour K) (p : Pair K) (hp : archRegular (archPairOf p)) :
    Finite (stabilizer (QuadricWeilBeta.Arch K) (badRepresentativeFour h s p)) ∧
      (Nat.card (stabilizer (QuadricWeilBeta.Arch K) (badRepresentativeFour h s p)):ℝ≥0∞) ≤
        (↑(∑ σ : ArchSectionLabels K,branchCount σ):ℝ≥0∞) := by
  obtain ⟨σ,hσ⟩ := bad_representative_four h s p hp
  exact ⟨Nat.finite_of_card_ne_zero (hσ.symm ▸ (branch_pos σ).ne'),
    Nat.cast_le.mpr (hσ.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)))⟩

end SelmerRank.HigherRecord
