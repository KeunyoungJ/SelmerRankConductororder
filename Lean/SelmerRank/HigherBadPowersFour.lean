import SelmerRank.HigherBadPairFour
import SelmerRank.HigherBadArithmetic

/-! Combine the two exceptional boxes at a common cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant QuarticPoint QuarticArchChart
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K] {k d : ℕ} {b ε s β η : ℝ}

theorem bad_boxes_four (h : BadPowers 20 24 (Module.finrank ℚ K) k d b ε s β η)
    (R : ℝ) (hR : 0 < R) :
    ∃ L M Z₀ : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀,
      let E := quadricDeltaStarData.largeBadIdealBox (K:=K)
        (R*Z^(boxExponent 24 (Module.finrank ℚ K) ε)) (Z^β) ∪
        {a : Fin 20 → 𝓞 K | (∀ i, a i ∈ integralArchBox (R*Z^(boxExponent 24 (Module.finrank ℚ K) ε))) ∧
          pencilException a}
      E.Finite ∧ (E.ncard:ℝ) ≤ L*Z^(5/6-β/(8*24))+M*Z^(5/6-1/(16*(24:ℝ)*Module.finrank ℚ K)) := by
  obtain ⟨L,Z₀,hL,hZ₀,h₁⟩ := large_box_bound quadricDeltaStarData
    (by decide) (by decide) (by decide) h R hR
  obtain ⟨M,hM,h₂⟩ := sparse_box_four h R hR
  refine ⟨L,M,Z₀,hL.le,hM.le,hZ₀,fun Z hZ => ?_⟩
  obtain ⟨hf,hh⟩ := h₁ Z hZ
  obtain ⟨hf',hh'⟩ := h₂ Z (by linarith)
  exact ⟨hf.union hf',(Nat.cast_le.mpr (Set.ncard_union_le _ _)).trans
    ((Nat.cast_add _ _).le.trans (add_le_add hh hh'))⟩


theorem bad_body_box_four (D : ∀ q : Class K, CoverFour q)
    (h : ClassGroup (𝓞 K) → ℝ → BranchFour K → QuadricWeilBeta.Arch K)
    (H : ℝ) (hH : 0 < H)
    (hr : ∀ c Z, 0 < Z → ∀ (s : BranchFour K) p, quarticShellSlice (chosenContent c) Z p →
        mixedPair p ∈ tupleBase s.1 → ∀ v i,
          ‖(h c Z s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ H * height K (Real.log Z/24))
    (q : Class K) (u : 𝓞 K) :
    ∃ R : ℝ, 0 < R ∧ ∀ c Z, 1 ≤ Z → 0 ≤ ε →
      ∀ (f : Labels K 20 k → ArchPair K → ℝ), ∀ g ∈ bodyCoreFour D Z ε q, ∀ j y,
      embedding y ∈ windowFour (h c Z) g (pivotFour K) (cutDomain (chosenContent c) Z f none) j →
      ∀ z : Fin 20 → 𝓞 K, (∀ i, (z i:K) = (u:K)*y i) →
      ∀ i, z i ∈ integralArchBox (R*Z^(boxExponent 24 (Module.finrank ℚ K) ε)) := by
  obtain ⟨A,hA,ha⟩ := real_box_four (D q).B
    (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i)) (pivotFour K) pivot_four.1 H hH
  obtain ⟨R,hR,ht⟩ := cleared_box (d:=20) u A (zero_lt_one.trans_le hA)
  refine ⟨R,hR,fun c Z hZ hε f g hg j y hy z hz => ?_⟩
  obtain ⟨w,hw,v,hv,he⟩ := layer_box_four (h c Z) g (pivotFour K)
    (cutDomain (chosenContent c) Z f none) (H*height K (Real.log Z/24))
    (fun s p hp => hr c Z (zero_lt_one.trans_le hZ) s p hp.1 hp.2) j _ hy
  refine ht _ (by positivity) y z hz ?_
  rw [he]
  exact ha Z ε hZ hε g hg w hw v hv

end SelmerRank.HigherRecord
