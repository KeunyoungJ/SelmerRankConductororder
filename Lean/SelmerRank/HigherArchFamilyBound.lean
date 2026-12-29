import SelmerRank.HigherArchWindowInvariant
import SelmerRank.HigherArchLayerMass

/-! Positive layers bound each selected orbit, and every point in a
layer has an archimedean representative of the same uniform radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory MulAction Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K]

theorem layer_weight_four (h : BranchFour K → QuadricWeilBeta.Arch K)
    (g : QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K))
    (D : Set (ArchPair K)) (s : BranchFour K) (p : ArchPair K)
    (hp : p ∈ signBase D s.1)
    (y : Fin 20 → K) (r : Vectors K 20) (hr : r = h s • sectionAt (sectionsFour s.1 s.2) p)
    (hc : branchCount s.1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) r)) :
    weightOf r (embed y) g W ≤ ∑ j : LayerFour K, if embedding y ∈ windowFour h g W D j then
      ENNReal.ofReal ((branchCount j.1.1:ℝ)⁻¹) else 0 := by
  let : Finite (stabilizer (QuadricWeilBeta.Arch K) r) :=
    Nat.finite_of_card_ne_zero (Nat.ne_of_gt ((branch_pos s.1).trans_le hc))
  refine weight_layers (fun t : BranchFour K => branchCount t.1) s r (embed y) g W
    (fun j => embedding y ∈ windowFour h g W D j) (branch_pos _) hc (fun j hw => ?_)
  obtain ⟨w,hi,hw⟩ := hw
  refine ⟨p,hp,(Set.le_encard_iff_exists_fin_injective _ _).mpr ⟨w,fun i => ⟨(hw i).1,?_⟩,hi⟩⟩
  rw [←coords_embed,(hw i).2,hr]

theorem layer_weight_five (h g : PfaffianWeilBeta.Arch K)
    (W : Set (PfaffianWeilBeta.Arch K)) (D : Set (ArchPair K)) (p : ArchPair K)
    (hp : p ∈ D)
    (y : Fin 50 → K) (r : Vectors K 50) (hr : r = h • sectionAt (sectionsFive K) p)
    (hc : 5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) r)) :
    weightOf r (embed y) g W ≤ ∑ j : LayerFive K, if embedding y ∈ windowFive h g W D j then
      ENNReal.ofReal (((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹) else 0 := by
  let : Finite (stabilizer (PfaffianWeilBeta.Arch K) r) :=
    Nat.finite_of_card_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hc))
  have hm := weight_layers (fun _ : Unit => 5^Module.finrank ℚ K) () r (embed y) g W
    (fun j => embedding y ∈ windowFive h g W D j.2) (by positivity) hc (fun j hw => by
      obtain ⟨w,hi,hw⟩ := hw
      refine ⟨p,hp,(Set.le_encard_iff_exists_fin_injective _ _).mpr ⟨w,fun i => ⟨(hw i).1,?_⟩,hi⟩⟩
      rw [←coords_embed,(hw i).2,hr])
  rw [Fintype.sum_sigma,Fintype.sum_unique] at hm
  exact hm


theorem layer_box_four (h : BranchFour K → QuadricWeilBeta.Arch K)
    (g : QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K))
    (D : Set (ArchPair K)) (B : ℝ)
    (hr : ∀ s : BranchFour K, ∀ p ∈ signBase D s.1, ∀ v i,
      ‖(h s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ B)
    (j : LayerFour K) (x : Index 20 K → ℝ) (hx : x ∈ windowFour h g W D j) :
    ∃ z ∈ W, ∃ v : Vectors K 20, (∀ u i, ‖v u i‖ ≤ B) ∧
      x = vectorCoords (action actFour g (action actFour z v)) := by
  obtain ⟨p,hp,z,hz,he⟩ := window_witness _ _ _ _ _ _ _ hx
  refine ⟨z,hz,_,hr j.1 p hp,?_⟩
  rw [he,archActionFour_smul g,archActionFour_smul z]

theorem layer_box_five (h g : PfaffianWeilBeta.Arch K)
    (W : Set (PfaffianWeilBeta.Arch K)) (D : Set (ArchPair K)) (B : ℝ)
    (hr : ∀ p ∈ D, ∀ v i, ‖(h • sectionAt (sectionsFive K) p) v i‖ ≤ B)
    (j : LayerFive K) (x : Index 50 K → ℝ) (hx : x ∈ windowFive h g W D j) :
    ∃ z ∈ W, ∃ v : Vectors K 50, (∀ u i, ‖v u i‖ ≤ B) ∧
      x = vectorCoords (action actFive g (action actFive z v)) := by
  obtain ⟨p,hp,z,hz,he⟩ := window_witness (sectionsFive K) h g W D j.val x hx
  refine ⟨z,hz,_,hr p hp,?_⟩
  rw [he,archActionFive_smul g,archActionFive_smul z]

theorem section_stabilizer {G X : Type} [Group G] [MulAction G X]
    (r : X) (h : G) : Nat.card (stabilizer G (h • r)) = Nat.card (stabilizer G r) :=
  (Nat.card_congr (stabilizerEquivStabilizer (g:=h) (a:=r) rfl).toEquiv).symm

theorem common_radius {T : Type} [Fintype T] {G : Type} (P : T → ℝ → G → ℝ → Prop)
    (hP : ∀ t, ∃ H : ℝ, 0 < H ∧ ∀ Z : ℝ, 0 < Z → ∃ g, P t Z g H)
    (hm : ∀ t Z g H H', H ≤ H' → P t Z g H → P t Z g H') :
    ∃ H : ℝ, 0 < H ∧ ∃ g : T → ℝ → G, ∀ t Z, 0 < Z → P t Z (g t Z) H := by
  choose H hH h using hP
  obtain ⟨B,hB⟩ := Finite.bddAbove_range H
  let R := max 1 B
  have e : ∀ t Z, ∃ g, 0 < Z → P t Z g R := by
    intro t Z
    by_cases hz : 0 < Z
    · obtain ⟨g,hg⟩ := h t Z hz
      exact ⟨g,fun _ => hm t Z g _ _ ((hB (mem_range_self t)).trans (le_max_right _ _)) hg⟩
    · obtain ⟨g,_⟩ := h t 1 zero_lt_one
      exact ⟨g,fun h => (hz h).elim⟩
  choose g hg using e
  exact ⟨R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),g,hg⟩


theorem common_four_radius :
    ∃ H : ℝ, 0 < H ∧ ∃ g : ClassGroup (𝓞 K) → ℝ → BranchFour K → QuadricWeilBeta.Arch K,
      ∀ c Z, 0 < Z → ∀ s p, quarticShellSlice (chosenContent c) Z p →
        mixedPair p ∈ tupleBase s.1 → ∀ v i,
          ‖(g c Z s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ H * height K (Real.log Z/24) := by
  apply common_radius (G:=BranchFour K → QuadricWeilBeta.Arch K) (fun c Z g H => ∀ (s : BranchFour K) p, quarticShellSlice (chosenContent c) Z p →
    mixedPair p ∈ tupleBase s.1 → ∀ v i,
      ‖(g s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ H * height K (Real.log Z/24))
    (fun c => fixed_shell_four (chosenContent c))
  exact fun _ _ _ _ _ h h' s p hp hs v i => (h' s p hp hs v i).trans
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

theorem common_five_radius :
    ∃ H : ℝ, 0 < H ∧ ∃ g : ClassGroup (𝓞 K) → ℝ → PfaffianWeilBeta.Arch K,
      ∀ c Z, 0 < Z → ∀ p, quarticShellSlice (chosenContent c) Z p →
        ∀ v i, ‖(g c Z • sectionAt (sectionsFive K) p) v i‖ ≤ H * height K (Real.log Z/60) := by
  apply common_radius (G:=PfaffianWeilBeta.Arch K) (fun c Z g H => ∀ p, quarticShellSlice (chosenContent c) Z p →
    ∀ v i, ‖(g • sectionAt (sectionsFive K) p) v i‖ ≤ H * height K (Real.log Z/60))
    (fun c => fixed_shell_five (chosenContent c))
  exact fun _ _ _ _ _ h h' p hp v i => (h' p hp v i).trans
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

end SelmerRank.HigherRecord
