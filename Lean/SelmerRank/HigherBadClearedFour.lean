import SelmerRank.HigherBadAverageFour
import SelmerRank.HigherMissedOrder
import SelmerRank.HigherPencilResidue

/-! A bad quartic point either belongs to the two sparse boxes or
has a small bad ideal and an exceptional invariant pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HigherWeilNormalized
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction CubicWeilFinite HomogeneousDiscriminant
attribute [local instance] QuarticPGLChart.completionNormed
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (q : Class K) (t : Data 20 K) (h : ∀ v (y : Fin 20 → LocalField v), beta q v • y = twist t v y)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (hS : ∀ v ∈ S, 1 ≤ coeffOrder v (u:K))

include h hu hS in
theorem bad_cleared_four (z : GlobalTwistedVectors (twist t)) (p : Pair K)
    (hp : invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2)
    (y : Fin 20 → 𝓞 K) (hy : ∀ i, (y i:K) = (u:K) * z.val i) :
    ∃ hd : quadricDeltaStarData.eval y ≠ 0,
      quadricDeltaStarInvariantPair.pairOfVector y hd = twistPair (clearingFourUnit u hu ^ 2) p ∧
      size quadricDeltaStarData S (globalRecord t z) (quadricDeltaStarData.activePrimes S (globalRecord t z)) ≤
        ((quadricDeltaStarData.squareDiscIdeal y).absNorm:ℝ) := by
  have he : quadricDeltaStarData.eval z.val = 24^12 * (shortCurve p).Δ := by
    rw [quadricDeltaStarInvariantPair.eval_formula,shortCurve_discriminant,←hp.1,←hp.2]
    simp only [invFour,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  obtain ⟨hd,hr⟩ := clearing_bound quadricDeltaStarData S (by decide) (globalRecord t z)
    u hu hS z.val (he ▸ mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) y hy (fun v => by
      rw [he]
      exact record_four p z.val hp v (beta q v) _ ((global_cast t z v).trans (h v _).symm))
  exact ⟨hd,cleared_pair_four u hu _ _ hd hy p hp,hr⟩


local instance badFourActionLocal : MulAction (GroupFour K) (Fin (19+1) → K) := QuadricAdelicAction.action K

include h hu hS in
theorem bad_point_four (k : ℕ) (hLow : LowFour K)
    (hExc : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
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
    (r : BranchFour K → QuadricWeilBeta.Arch K) (g : QuadricWeilBeta.Arch K)
    (L B : ℝ) (T : Finset (Pair K))
    (hT : ∀ (p : Pair K) (y : Fin 20 → 𝓞 K) (hd : quadricDeltaStarData.eval y ≠ 0),
      quadricDeltaStarInvariantPair.pairOfVector y hd = twistPair (clearingFourUnit u hu ^ 2) p →
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      ((quadricDeltaStarData.badIdeal y).val.absNorm:ℝ) ≤ L →
      (Z^b < ((quadricDeltaStarData.squareDiscIdeal y).absNorm:ℝ) ∨
        p ∈ tested hC U c X Z ∧ (rationalTorsionException 4 (pairClass p) ∨
          p ∈ omitted hC 4 U c S b X Z)) → p ∈ T)
    (z : GlobalTwistedVectors (twist t))
    (hz : badWindow (R:=GroupFour K) quadricDeltaStarData S k t (fun v => localFour v (chosenContent c))
      (fun j l => windowFour r g (pivotFour K) (cutDomain (chosenContent c) Z f (some l)) j)
      (fun j => windowFour r g (pivotFour K) (cutDomain (chosenContent c) Z f none) j) (Z^b) x z)
    (y : Fin 20 → 𝓞 K) (hy : ∀ i, (y i:K) = (u:K)*z.val i)
    (hbox : ∀ i, y i ∈ integralArchBox B) :
    y ∈ quadricDeltaStarData.largeBadIdealBox B L ∪
      {a : Fin 20 → 𝓞 K | (∀ i, a i ∈ integralArchBox B) ∧ pencilException a} ∨
      ∃ j : LayerFour K, ∃ p ∈ T,
        archRegular (archPairOf p) ∧ mixedPair (archPairOf p) ∈ tupleBase j.1.1 ∧
        badPredicateFour q u p L z.val ∧ ∃ w ∈ pivotFour K,
        embedding z.val = vectorCoords (g • (w • (r j.1 • sectionAt (sectionsFour j.1.1 j.1.2) (archPairOf p)))) := by
  obtain ⟨j,p,hp,ha,hs,hw,hr⟩ := bad_window_four hC U c S b X Z k hLow hExc hcontent q t h x ht
    f hTest r g _ z hz
  obtain ⟨hd,hpair,hsize⟩ := bad_cleared_four S q t h u hu hS z p ha y hy
  by_cases hl : ((quadricDeltaStarData.badIdeal y).val.absNorm:ℝ) ≤ L
  · have hgood : p ∈ T ∨ (resolvent z.val).projectiveRoots.Nonempty := by
      rcases hr with hr|⟨ht',ho⟩
      · exact Or.inl (hT p y hd hpair hp hl (Or.inl (hr.trans_le hsize)))
      rcases compressed_four hC U c S b X Z p z.val ho with ht''|ht''|ht''
      · exact Or.inl (hT p y hd hpair hp hl (Or.inr ⟨ht',Or.inl ht''⟩))
      · exact Or.inl (hT p y hd hpair hp hl (Or.inr ⟨ht',Or.inr ht''⟩))
      · exact Or.inr ht''
    rcases hgood with hT'|hroot
    · refine Or.inr ⟨j,p,hT',hp.1.1,hs,⟨(recover_integral_four q t h z).choose,ha.1,ha.2,?_⟩,hw⟩
      intro y' hy'
      have he : y' = y := funext fun i => RingOfIntegers.coe_injective ((hy' i).trans (hy i).symm)
      rwa [he]
    · have he : ((↑) ∘ y : Fin 20 → K) = (u:K) • z.val := funext hy
      exact Or.inl (Or.inr ⟨hbox,by rw [pencilException,he]; exact small_pencil_scale _ _ hroot⟩)
  exact Or.inl (Or.inl ⟨hbox,hd,lt_of_not_ge hl⟩)

end SelmerRank.HigherRecord
