import SelmerRank.HigherArchExactCard
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory MulAction Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticArchChart.completionCharZero QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
attribute [local instance 2000] archActionFour archActionFive QuadricAdelicAction.action
variable {K : Type} [Field K] [NumberField K]


theorem root_branch_unique (z : Fin 2 → ℝ) (hz : threeReal (z 0) (z 1))
    (a b : Bool) (g : QuadricWeilGroup.GroupFour ℝ) (h : g • rootBranch a z = rootBranch b z) :
    a = b := by
  cases a <;> cases b
  · rfl
  · exact (root_branch_distinct z hz ⟨g⁻¹,by rw [←h,inv_smul_smul]⟩).elim
  · exact (root_branch_distinct z hz ⟨g,h⟩).elim
  · rfl

theorem section_four_distinct (σ : ArchSectionLabels K) (p : ArchPair K)
    (hp : mixedPair p ∈ tupleBase σ) (a b : ArchSectionIndex σ) (g : QuadricWeilBeta.Arch K)
    (h : g • sectionAt (sectionsFour σ a) p = sectionAt (sectionsFour σ b) p) :
    a = b := by
  funext v
  apply Subtype.ext
  by_cases hv : v.IsReal ∧ σ v = true
  · let w : RealPlaces K := ⟨v,hv.1⟩
    let e := Completion.ringEquivRealOfIsReal hv.1
    let z : Fin 2 → ℝ := ![p.1.1 w,p.2.1 w]
    have hs := section_sign σ p hp w hv.2
    have he := congrArg (fun x : Vectors K 20 => e ∘ x v) h
    change e.toRingHom ∘ ((g v) • sectionAt (sectionsFour σ a) p v) = e.toRingHom ∘ sectionAt (sectionsFour σ b) p v at he
    rw [QuadricAdelicAction.smul_map e.toRingHom] at he
    simp only [sectionAt,dite_eq_left hv.1,sectionsFour,hv.2,ite_true] at he
    apply root_branch_unique z hs _ _ (QuadricWeilGroup.liftGroup e.toRingHom (g v))
    convert he using 2 <;> funext i <;> exact (e.apply_symm_apply _).symm
  · have hfalse (u : ArchSectionIndex σ) : (u v).val = false := by
      have hu := (u v).property
      by_cases hv' : v.IsReal
      · rw [archLabelAllowed,ite_eq_left hv'] at hu
        exact Bool.eq_false_iff.mpr (fun hb => hv ⟨hv',hu hb⟩)
      · rw [archLabelAllowed,ite_eq_right hv'] at hu
        exact hu
    rw [hfalse,hfalse]

end SelmerRank.HigherRecord
