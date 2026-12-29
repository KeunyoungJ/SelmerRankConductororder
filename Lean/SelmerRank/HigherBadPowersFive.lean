import SelmerRank.HigherBadCountFive
import SelmerRank.HigherBadArithmetic

/-! Combine the two exceptional boxes at a common cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant QuarticPoint QuarticArchChart
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable {K : Type} [Field K] [NumberField K] {k d : ℕ} {b ε s β η : ℝ}

theorem bad_boxes_five (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (h : BadPowers 50 60 (Module.finrank ℚ K) k d b ε s β η)
    (R : ℝ) (hR : 0 < R) :
    ∃ L M Z₀ : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀,
      let E := (pfaffianScaledDiscriminantData hD).largeBadIdealBox (K:=K)
        (R*Z^(boxExponent 60 (Module.finrank ℚ K) ε)) (Z^β) ∪
        {a : Fin 50 → 𝓞 K | (∀ i, a i ∈ integralArchBox (R*Z^(boxExponent 60 (Module.finrank ℚ K) ε))) ∧
          fiveException a}
      E.Finite ∧ (E.ncard:ℝ) ≤ L*Z^(5/6-β/(8*60))+M*Z^(5/6-1/(16*(60:ℝ)*Module.finrank ℚ K)) := by
  obtain ⟨L,Z₀,hL,hZ₀,h₁⟩ := large_box_bound (pfaffianScaledDiscriminantData hD)
    (by decide) (by decide) (by decide) h R hR
  obtain ⟨M,hM,h₂⟩ := sparse_box_five hInv h R hR
  refine ⟨L,M,Z₀,hL.le,hM.le,hZ₀,fun Z hZ => ?_⟩
  obtain ⟨hf,hh⟩ := h₁ Z hZ
  obtain ⟨hf',hh'⟩ := h₂ Z (by linarith)
  exact ⟨hf.union hf',(Nat.cast_le.mpr (Set.ncard_union_le _ _)).trans
    ((Nat.cast_add _ _).le.trans (add_le_add hh hh'))⟩


theorem bad_body_box_five (D : ∀ q : Class K, CoverFive q)
    (h : ClassGroup (𝓞 K) → ℝ → PfaffianWeilBeta.Arch K)
    (H : ℝ) (hH : 0 < H)
    (hr : ∀ c Z, 0 < Z → ∀ p, quarticShellSlice (chosenContent c) Z p →
        ∀ v i,
          ‖(h c Z • sectionAt (sectionsFive K) p) v i‖ ≤ H * height K (Real.log Z/60))
    (q : Class K) (u : 𝓞 K) :
    ∃ R : ℝ, 0 < R ∧ ∀ c Z, 1 ≤ Z → 0 ≤ ε →
      ∀ (f : Labels K 50 k → ArchPair K → ℝ), ∀ g ∈ bodyCoreFive D Z ε q, ∀ j y,
      embedding y ∈ windowFive (h c Z) g (pivotFive K) (cutDomain (chosenContent c) Z f none) j →
      ∀ z : Fin 50 → 𝓞 K, (∀ i, (z i:K) = (u:K)*y i) →
      ∀ i, z i ∈ integralArchBox (R*Z^(boxExponent 60 (Module.finrank ℚ K) ε)) := by
  obtain ⟨A,hA,ha⟩ := real_box_five (D q).B
    (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i)) (pivotFive K) pivot_five.1 H hH
  obtain ⟨R,hR,ht⟩ := cleared_box (d:=50) u A (zero_lt_one.trans_le hA)
  refine ⟨R,hR,fun c Z hZ hε f g hg j y hy z hz => ?_⟩
  obtain ⟨w,hw,v,hv,he⟩ := layer_box_five (h c Z) g (pivotFive K)
    (cutDomain (chosenContent c) Z f none) (H*height K (Real.log Z/60))
    (fun p hp => hr c Z (zero_lt_one.trans_le hZ) p hp) j _ hy
  refine ht _ (by positivity) y z hz ?_
  rw [he]
  exact ha Z ε hZ hε g hg w hw v hv

end SelmerRank.HigherRecord
