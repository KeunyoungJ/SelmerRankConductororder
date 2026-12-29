import SelmerRank.HigherBadOneFive

/-! The error terms are uniform in the content and beta classes,
with the conductor test and all cell tests at their actual precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open CubicWeilFinite HigherWeilLattice
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
variable {K : Type} [Field K] [NumberField K] [Fintype (Class K)] (hC : LocalConductorInput K)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hW : WeilPGL2Input K) (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hBW : BarroeroWidmerInput)
    (D : ∀ q : Class K, CoverFive q)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit) (hLow : LowFive K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (k : ℕ)

include hW hA hS hred hI hf hBW hInv hB hLow hSt hP in
theorem bad_estimate_five (U : ℝ → IsoClass K → ℝ)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → ArchPair K → ℝ)
    (hTest : ∀ c q X Z, 0 < X → ∀ (t : Data 50 K), (∀ v (u : Fin 50 → LocalField v), beta q v • u = twist t v u) →
      ∀ (p : Pair K) (z : GlobalTwistedVectors (twist t)),
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) →
      (invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2) →
      f c X (labels (pfaffianScaledDiscriminantData hD) k (globalRecord t z)
        (T c ∪ (pfaffianScaledDiscriminantData hD).activePrimes (T c) (globalRecord t z))) (archPairOf p) = 1 →
      p ∈ tested hC U c X Z) :
    ∃ b ε s, WindowPowers 50 60 (Module.finrank ℚ K) k b ε s ∧
      BadEstimateFive hC U T hD N₀ D b ε k f := by
  obtain ⟨d,_,ho⟩ := orbit_bound_five hred (localInertiaCriterion_of_restriction hI) C hf hInv hD N₀ hB hLow
  have hn := Module.finrank_pos (R:=ℚ) (M:=K)
  obtain ⟨b,ε,s,β,η,hb⟩ := bad_powers 50 60 (Module.finrank ℚ K) k d (by decide) (by decide) hn
  refine ⟨b,ε,s,hb.window,?_⟩
  intro h F hH hF
  obtain ⟨H,hH,hr⟩ := hH
  have hfin := volume_finite (fun q => gauge K (F q)) _ _ factor_nonzero
    (by simp : (5:ℝ≥0∞) ≠ ⊤) (volumesFive hW F hF)
  let J := ClassGroup (𝓞 K) × Class K
  choose u hu A ha huS hc hO using ho η hb.orbit
  have hh (i : J) := bad_estimate_one_five hC U i.1 (T i.1) hInv hD N₀ hB hW hBW hA hSt hP (hS i.1) hLow hb D
    i.2 (F i.2) (hF _) (hfin _) h H hH hr (f i.1) (hTest i.1 i.2)
    _ (hu i.2 (T i.1)) _ (ha i.2 (T i.1)) (huS i.2 (T i.1)) (hc i.2 (T i.1)) (hO i.2 (T i.1))
  choose M Y hM hY hbound using hh
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ Y Finset.univ_nonempty
  obtain ⟨ha,ha'⟩ := bad_exponent_bounds (by decide) hn hb
  refine ⟨_,∑ i, M i,Y i,ha,ha',Finset.sum_nonneg (fun i _ => hM i),hY i,?_⟩
  intro c q X Z hX hZ x ht t ht' P A B
  let j : J := (c,q)
  obtain ⟨E,hE,he⟩ := hbound j X Z hX ((hi j (Finset.mem_univ _)).trans hZ) x ht t ht' P
  refine ⟨E,hE,he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by
    have : 0 < Z := by linarith [hY i]
    positivity)))⟩
  exact Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ j)

end SelmerRank.HigherRecord
