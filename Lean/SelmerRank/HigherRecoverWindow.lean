import SelmerRank.HigherArchWindowInvariant
import SelmerRank.HigherArchTestFamily
import SelmerRank.HigherPfaffianArchPlace

/-! Rational members of either an uncut or a labeled layer determine
a rational invariant pair in the same archimedean region. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField NumberField.InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherLocalModels HigherWeilNormalized HigherWeilLattice QuarticPoint QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] (D : Set (ArchPair K))
    (hr : ∀ p ∈ D, archRegular p)

local instance recoverWindowChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hr in
theorem recover_window_four (h : BranchFour K → QuadricWeilBeta.Arch K)
    (g : QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K))
    (j : LayerFour K) (y : Fin 20 → K) (hy : embedding y ∈ windowFour h g W D j) :
    ∃ p : Pair K, (invFour y 0 = p.val.1 ∧ invFour y 1 = p.val.2) ∧
      archPairOf p ∈ D ∧ mixedPair (archPairOf p) ∈ tupleBase j.1.1 ∧
      ∃ w ∈ W, embedding y = vectorCoords
        (g • (w • (h j.1 • sectionAt (sectionsFour j.1.1 j.1.2) (archPairOf p)))) := by
  obtain ⟨r,hr',w,hw,he⟩ := window_witness _ _ _ _ _ _ _ hy
  have hv := invariant_window_four j.1 r hr'.2 (g*w*h j.1) y (by rw [mul_smul,mul_smul]; exact he)
  obtain ⟨p,h₁,h₂,hp⟩ := rational_arch_pair r (hr r hr'.1) _ hv
  exact ⟨p,⟨h₁,h₂⟩,by rw [hp]; exact ⟨hr'.1,hr'.2,w,hw,he⟩⟩

include hr in
theorem recover_window_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (h g : PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K))
    (j : LayerFive K) (y : Fin 50 → K) (hy : embedding y ∈ windowFive h g W D j) :
    ∃ p : Pair K, (invFive hD N₀ y 0 = p.val.1 ∧ invFive hD N₀ y 1 = p.val.2) ∧
      archPairOf p ∈ D ∧
      ∃ w ∈ W, embedding y = vectorCoords (g • (w • (h • sectionAt (sectionsFive K) (archPairOf p)))) := by
  obtain ⟨r,hr',w,hw,he⟩ := window_witness _ _ _ _ _ _ _ hy
  have hv := invariant_window_five hInv hD N₀ r (g*w*h) y (by rw [mul_smul,mul_smul]; exact he)
  obtain ⟨p,h₁,h₂,hp⟩ := rational_arch_pair r (hr r hr') _ hv
  exact ⟨p,⟨h₁,h₂⟩,by rw [hp]; exact ⟨hr',w,hw,he⟩⟩


theorem recover_arch_four (s : BranchFour K) (p : ArchPair K) (g : QuadricWeilBeta.Arch K)
    (y : Fin 20 → K) (hy : embedding y = vectorCoords (g • sectionAt (sectionsFour s.1 s.2) p)) :
    ∀ v, solubleFour (embed y v) := by
  rw [←coords_embed] at hy
  have he := vectorCoords_injective hy
  intro v
  rw [he]
  apply quadric_invariant
  rw [sectionAt]
  by_cases hv : v.IsReal
  · rw [dite_eq_left hv]
    apply quadric_soluble_map
    simp only [sectionsFour]
    split
    · exact root_branch_soluble _ _
    · exact quadric_section_soluble _
  · rw [dite_eq_right hv]
    exact quadric_soluble_map _ _ (quadric_section_soluble _)

theorem recover_arch_five (p : ArchPair K) (g : PfaffianWeilBeta.Arch K)
    (y : Fin 50 → K) (hy : embedding y = vectorCoords (g • sectionAt (sectionsFive K) p)) :
    ∀ v, solubleFive (embed y v) := by
  rw [←coords_embed] at hy
  have he := vectorCoords_injective hy
  intro v
  rw [he]
  apply pfaffian_invariant
  rw [sectionAt]
  by_cases hv : v.IsReal
  · rw [dite_eq_left hv]
    exact pfaffian_soluble_map _ _ (pfaffian_section_soluble _)
  · rw [dite_eq_right hv]
    exact pfaffian_soluble_map _ _ (pfaffian_section_soluble _)

end SelmerRank.HigherRecord
