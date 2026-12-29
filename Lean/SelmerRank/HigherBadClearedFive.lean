import SelmerRank.HigherBadAverageFive
import SelmerRank.HigherMissedOrder
import SelmerRank.HigherFiveReduction

/-! A bad pfaffian point either belongs to the two sparse boxes or
has a small bad ideal and an exceptional invariant pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HigherWeilNormalized
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction CubicWeilFinite HomogeneousDiscriminant
attribute [local instance] QuarticPGLChart.completionNormed
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (q : Class K) (t : Data 50 K) (h : ∀ v (y : Fin 50 → LocalField v), beta q v • y = twist t v y)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (hS : ∀ v ∈ S, 1 ≤ coeffOrder v (u:K))

include hInv h hu hS in
theorem bad_cleared_five (z : GlobalTwistedVectors (twist t)) (p : Pair K)
    (hp : invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2)
    (y : Fin 50 → 𝓞 K) (hy : ∀ i, (y i:K) = (u:K) * z.val i) :
    ∃ hd : (pfaffianScaledDiscriminantData hD).eval y ≠ 0,
      (pfaffianActualInvariantPair hD N₀).pairOfVector y hd = twistPair (clearingFiveUnit u hu ^ 2) p ∧
      size (pfaffianScaledDiscriminantData hD) S (globalRecord t z) ((pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z)) ≤
        (((pfaffianScaledDiscriminantData hD).squareDiscIdeal y).absNorm:ℝ) := by
  have he : (pfaffianScaledDiscriminantData hD).eval z.val = 6^12 * (shortCurve p).Δ := by
    rw [(pfaffianActualInvariantPair hD N₀).eval_formula,shortCurve_discriminant,←hp.1,←hp.2]
    simp only [invFive,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  obtain ⟨hd,hr⟩ := clearing_bound (pfaffianScaledDiscriminantData hD) S (by decide) (globalRecord t z)
    u hu hS z.val (he ▸ mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) y hy (fun v => by
      rw [he]
      exact record_five hInv hD N₀ p z.val hp v (beta q v) _ ((global_cast t z v).trans (h v _).symm))
  exact ⟨hd,cleared_pair_five hD N₀ u hu _ _ hd hy p hp,hr⟩


local instance badFiveActionLocal : MulAction (GroupFive K) (Fin (49+1) → K) := PfaffianAdelicAction.action K

include hInv hB h hu hS in
theorem bad_point_five (k : ℕ) (hLow : LowFive K)
    (hExc : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
    (x : Retained hC 5 U c S b X Z → Fin 50 → K)
    (ht : ∀ i, ∃ a : GroupFive (AlgebraicClosure K), Transporter (actualTranslationFive (shortCurve i.1.val))
      (retainedCocycle 5 hC U c S b X Z i) (x i) a)
    (f : Labels K 50 k → ArchPair K → ℝ)
    (hTest : ∀ (p : Pair K) (z : GlobalTwistedVectors (twist t)),
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) →
      (invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2) →
      f (labels (pfaffianScaledDiscriminantData hD) k (globalRecord t z)
        (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z))) (archPairOf p) = 1 →
      p ∈ tested hC U c X Z)
    (r : PfaffianWeilBeta.Arch K) (g : PfaffianWeilBeta.Arch K)
    (L B : ℝ) (T : Finset (Pair K))
    (hT : ∀ (p : Pair K) (y : Fin 50 → 𝓞 K) (hd : (pfaffianScaledDiscriminantData hD).eval y ≠ 0),
      (pfaffianActualInvariantPair hD N₀).pairOfVector y hd = twistPair (clearingFiveUnit u hu ^ 2) p →
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      (((pfaffianScaledDiscriminantData hD).badIdeal y).val.absNorm:ℝ) ≤ L →
      (Z^b < (((pfaffianScaledDiscriminantData hD).squareDiscIdeal y).absNorm:ℝ) ∨
        p ∈ tested hC U c X Z ∧ (rationalTorsionException 5 (pairClass p) ∨
          p ∈ omitted hC 5 U c S b X Z)) → p ∈ T)
    (z : GlobalTwistedVectors (twist t))
    (hz : badWindow (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t (fun v => localFive v hD N₀ (chosenContent c))
      (fun j l => windowFive r g (pivotFive K) (cutDomain (chosenContent c) Z f (some l)) j)
      (fun j => windowFive r g (pivotFive K) (cutDomain (chosenContent c) Z f none) j) (Z^b) x z)
    (y : Fin 50 → 𝓞 K) (hy : ∀ i, (y i:K) = (u:K)*z.val i)
    (hbox : ∀ i, y i ∈ integralArchBox B) :
    y ∈ (pfaffianScaledDiscriminantData hD).largeBadIdealBox B L ∪
      {a : Fin 50 → 𝓞 K | (∀ i, a i ∈ integralArchBox B) ∧ fiveException a} ∨
      ∃ _j : LayerFive K, ∃ p ∈ T,
        archRegular (archPairOf p) ∧
        badPredicateFive hD N₀ q u p L z.val ∧ ∃ w ∈ pivotFive K,
        embedding z.val = vectorCoords (g • (w • (r • sectionAt (sectionsFive K) (archPairOf p)))) := by
  obtain ⟨j,p,hp,ha,hw,hr⟩ := bad_window_five hC U c S b X Z k hInv hD N₀ hB hLow hExc hcontent q t h x ht
    f hTest r g _ z hz
  obtain ⟨hd,hpair,hsize⟩ := bad_cleared_five hInv hD N₀ S q t h u hu hS z p ha y hy
  by_cases hl : (((pfaffianScaledDiscriminantData hD).badIdeal y).val.absNorm:ℝ) ≤ L
  · have hgood : p ∈ T ∨ fiveException y := by
      rcases hr with hr|⟨ht',ho⟩
      · exact Or.inl (hT p y hd hpair hp hl (Or.inl (hr.trans_le hsize)))
      rcases compressed_five hC U c S b X Z p z.val ho with ht''|ht''|ht''
      · exact Or.inl (hT p y hd hpair hp hl (Or.inr ⟨ht',Or.inl ht''⟩))
      · exact Or.inl (hT p y hd hpair hp hl (Or.inr ⟨ht',Or.inr ht''⟩))
      · exact Or.inr (five_exception hC c X Z p (Finset.mem_filter.mp ht').1 u hu _ _ hy ht'')
    rcases hgood with hT'|hroot
    · refine Or.inr ⟨j,p,hT',hp.1.1,⟨(recover_integral_five q t h z).choose,ha.1,ha.2,?_⟩,hw⟩
      intro y' hy'
      have he : y' = y := funext fun i => RingOfIntegers.coe_injective ((hy' i).trans (hy i).symm)
      rwa [he]
    · exact Or.inl (Or.inr ⟨hbox,hroot⟩)
  exact Or.inl (Or.inl ⟨hbox,hd,lt_of_not_ge hl⟩)

end SelmerRank.HigherRecord
