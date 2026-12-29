import SelmerRank.HigherPointwiseVolume

/-! A pointwise majorant on the compact core suffices for each dyadic test. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherSiegel
open QuarticPoint CubicWeilUnfold WeilPairAdmissible
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ)

variable (hW : WeilPGL2Input K)
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hb : 0 < b) (hb' : b ≤ 1)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (H ε : ℝ) (hH : 0 < H) (he : 0 < ε) (he' : ε ≤ 1/10)

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFour q) (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (hw₀ : W ∈ 𝓝 (1 : QuadricWeilBeta.Arch K))

include hW hU hA hS hred hI hf hb hb' hL hH he he' hw hw₀ in
theorem pointwiseFour
    (Z₀ : ℝ) (hZ₀ : 2 ≤ Z₀)
    (t : ℝ) (ht : 0 < t) (ht' : t < 5/6)
    (B : ClassGroup (𝓞 K) → Class K → ℝ) (hB : ∀ c q, 0 ≤ B c q)
    (hp : ∀ c X Z, 0 < X → Z₀ ≤ Z → ∀ q, 0 ≤ (localFactor K 4 / scalar K ^ 18).toReal*L X Z+B c q*Z^t)
    (hfamily : ∀ c X Z, 0 < X → Z₀ ≤ Z →
      let I := Retained hC 4 U c (T c) b X Z
      ∃ (x : I → Fin 20 → K) (r : I → Vectors K 20) (u : I → QuadricWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧ (∀ i, quadricDiscriminant (x i) ≠ 0) ∧
        (∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, exactFour (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFour K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)) ∧
        ∀ q g, g ∈ bodyCoreFour D Z ε q →
          (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFour x r W i q g) ≤ pointwise (gauge K) W (fun q => (localFactor K 4 / scalar K ^ 18).toReal*L X Z+B c q*Z^t) q g)
    : OneSidedRank.RawUpper hC 4 U := by
  let := gauge_haar hW
  have hV := (Measure.measure_pos_of_mem_nhds (gauge K) hw₀).ne'
  have hfin := (hw.measure_lt_top (μ:=gauge K)).ne
  let Φ := fun c X Z => pointwise (gauge K) W (fun q => (localFactor K 4 / scalar K ^ 18).toReal*L X Z+B c q*Z^t)
  refine upperFour hC U T b hW hU hA hS hred hI C hf hb hb' L hL H ε hH he he'
    D W hw hw₀ Z₀ hZ₀ Φ ?_ hfamily ?_
  · intro F hF c
    have hm := volume_finite _ _ _ factor_nonzero (by simp : (4:ℝ≥0∞) ≠ ⊤) (volumesFour hW F hF)
    exact pointwise_transfer _ W hfin hV F (fun Z => bodyCoreFour D Z ε) hm
      L _ t Z₀ ht ht' hZ₀ (B c) (hB c) (hp c)
  · intro F c X Z _ _ hF
    have hm := volume_finite _ _ _ factor_nonzero (by simp : (4:ℝ≥0∞) ≠ ⊤) (volumesFour hW F hF)
    exact pointwise_finite _ W hfin F _ hm _

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 5000] archActionFive
variable [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFive q) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (hw₀ : W ∈ 𝓝 (1 : PfaffianWeilBeta.Arch K))

include hW hU hA hS hred hI hf hb hb' hL hH he he' hw hw₀ in
theorem pointwiseFive (hInv : FisherPfaffianRelativeInvariantInput)
    (Z₀ : ℝ) (hZ₀ : 2 ≤ Z₀)
    (t : ℝ) (ht : 0 < t) (ht' : t < 5/6)
    (B : ClassGroup (𝓞 K) → Class K → ℝ) (hB : ∀ c q, 0 ≤ B c q)
    (hp : ∀ c X Z, 0 < X → Z₀ ≤ Z → ∀ q, 0 ≤ (localFactor K 5 / scalar K ^ 48).toReal*L X Z+B c q*Z^t)
    (hfamily : ∀ c X Z, 0 < X → Z₀ ≤ Z →
      let I := Retained hC 5 U c (T c) b X Z
      ∃ (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧ (∀ i, pfaffianDiscriminant (x i) ≠ 0) ∧
        (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, exactFive (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFive K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)) ∧
        ∀ q g, g ∈ bodyCoreFive D Z ε q →
          (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFive x r W i q g) ≤ pointwise (gauge K) W (fun q => (localFactor K 5 / scalar K ^ 48).toReal*L X Z+B c q*Z^t) q g)
    : OneSidedRank.RawUpper hC 5 U := by
  let := gauge_haar hW
  have hV := (Measure.measure_pos_of_mem_nhds (gauge K) hw₀).ne'
  have hfin := (hw.measure_lt_top (μ:=gauge K)).ne
  let Φ := fun c X Z => pointwise (gauge K) W (fun q => (localFactor K 5 / scalar K ^ 48).toReal*L X Z+B c q*Z^t)
  refine upperFive hC U T b hW hU hA hS hred hI C hf hb hb' L hL H ε hH he he'
    D W hw hw₀ hInv Z₀ hZ₀ Φ ?_ hfamily ?_
  · intro F hF c
    have hm := volume_finite _ _ _ factor_nonzero (by simp : (5:ℝ≥0∞) ≠ ⊤) (volumesFive hW F hF)
    exact pointwise_transfer _ W hfin hV F (fun Z => bodyCoreFive D Z ε) hm
      L _ t Z₀ ht ht' hZ₀ (B c) (hB c) (hp c)
  · intro F c X Z _ _ hF
    have hm := volume_finite _ _ _ factor_nonzero (by simp : (5:ℝ≥0∞) ≠ ⊤) (volumesFive hW F hF)
    exact pointwise_finite _ W hfin F _ hm _

end Five

end SelmerRank.HigherSiegel
