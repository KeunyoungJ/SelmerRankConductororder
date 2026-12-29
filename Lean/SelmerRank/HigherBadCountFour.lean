import SelmerRank.HigherBadClearedFour

/-! A common clearing of the beta lattice points permits applying the
orbit average to all bad layers simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HigherWeilNormalized
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction CubicWeilFinite HomogeneousDiscriminant
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)

local instance badCountFourAction : MulAction (GroupFour K) (Fin (19+1) → K) := QuadricAdelicAction.action K

theorem bad_count_four (hW : WeilPGL2Input K) (D : ∀ q : Class K, CoverFour q) (ε : ℝ)
    (k : ℕ) (hLow : LowFour K)
    (hExc : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
    (q : Class K) (t : Data 20 K) (h : ∀ v (y : Fin 20 → LocalField v), beta q v • y = twist t v y)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (hS : ∀ v ∈ S, 1 ≤ coeffOrder v (u:K))
    (hc : ∀ y, integralFour q y → ∃ z : Fin 20 → 𝓞 K, ∀ i, (z i:K) = (u:K)*y i)
    (x : Retained hC 4 U c S b X Z → Fin 20 → K)
    (ht : ∀ i, ∃ a : GroupFour (AlgebraicClosure K), Transporter (actualTranslationFour (shortCurve i.1.val))
      (retainedCocycle 4 hC U c S b X Z i) (x i) a)
    (f : Labels K 20 k → ArchPair K → ℝ)
    (hTest : ∀ (p : Pair K) (z : GlobalTwistedVectors (twist t)),
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) →
      (invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2) →
      f (labels quadricDeltaStarData k (globalRecord t z)
        (S ∪ quadricDeltaStarData.activePrimes S (globalRecord t z))) (archPairOf p) = 1 →
      p ∈ tested hC U c X Z)
    (F : Set (QuadricWeilBeta.Arch K)) (hF : IsFundamentalDomain (gammaFour q) F (gauge K))
    (r : BranchFour K → QuadricWeilBeta.Arch K) (L B A : ℝ) (T : Finset (Pair K))
    (hT : ∀ (p : Pair K) (y : Fin 20 → 𝓞 K) (hd : quadricDeltaStarData.eval y ≠ 0),
      quadricDeltaStarInvariantPair.pairOfVector y hd = twistPair (clearingFourUnit u hu ^ 2) p →
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      ((quadricDeltaStarData.badIdeal y).val.absNorm:ℝ) ≤ L →
      (Z^b < ((quadricDeltaStarData.squareDiscIdeal y).absNorm:ℝ) ∨
        p ∈ tested hC U c X Z ∧ (rationalTorsionException 4 (pairClass p) ∨
          p ∈ omitted hC 4 U c S b X Z)) → p ∈ T)
    (hP : ∀ p ∈ T, Finite (modelOrbits (rationalFour q) (badPredicateFour q u p L)) ∧
      (Nat.card (modelOrbits (rationalFour q) (badPredicateFour q u p L)):ℝ) ≤ A)
    (hbox : ∀ g ∈ bodyCoreFour D Z ε q, ∀ j y,
      embedding y ∈ windowFour r g (pivotFour K) (cutDomain (chosenContent c) Z f none) j →
      ∀ z : Fin 20 → 𝓞 K, (∀ i, (z i:K) = (u:K)*y i) → ∀ i, z i ∈ integralArchBox B)
    (P : Finset (GlobalTwistedVectors (twist t))) :
    let E := quadricDeltaStarData.largeBadIdealBox (K:=K) B L ∪
      {a : Fin 20 → 𝓞 K | (∀ i, a i ∈ integralArchBox B) ∧ pencilException a}
    let W := fun g => P.filter (badWindow (R:=GroupFour K) quadricDeltaStarData S k t
      (fun v => localFour v (chosenContent c))
      (fun j l => windowFour r g (pivotFour K) (cutDomain (chosenContent c) Z f (some l)) j)
      (fun j => windowFour r g (pivotFour K) (cutDomain (chosenContent c) Z f none) j) (Z^b) x)
    E.Finite → ∃ v : QuadricWeilBeta.Arch K → ℝ≥0∞, Measurable v ∧
      (∀ g ∈ F ∩ bodyCoreFour D Z ε q, ((W g).card:ℝ≥0∞) ≤ v g) ∧
      (∫⁻ g in F ∩ bodyCoreFour D Z ε q,v g ∂gauge K) ≤ (Fintype.card (LayerFour K):ℝ≥0∞)*
        ((E.ncard:ℝ≥0∞)*gauge K F + (T.card:ℝ≥0∞)*ENNReal.ofReal A*
          (↑(∑ σ : ArchSectionLabels K,branchCount σ):ℝ≥0∞)*gauge K (pivotFour K)⁻¹) := by
  intro E W he
  choose y hy using (fun z : GlobalTwistedVectors (twist t) => hc z.val (recover_integral_four q t h z).choose)
  have hi : Function.Injective y := by
    intro z z' hz
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ hu ((hy z i).symm.trans ((congrArg (fun a => (a i:K)) hz).trans (hy z' i)))
  refine bad_average_four hW q F hF _ r u L A T hP Subtype.val Subtype.val_injective y hi E he W ?_
  intro g hg z hz
  have hh := (Finset.mem_filter.mp hz).2
  obtain ⟨j,hj⟩ := hh.1
  exact bad_point_four hC U c S b X Z q t h u hu hS k hLow hExc hcontent x ht f hTest r g L B T hT
    z hh _ (hy z) (hbox g hg.2 j _ hj _ (hy z))

end SelmerRank.HigherRecord
