import SelmerRank.HigherBadClearedFive

/-! A common clearing of the beta lattice points permits applying the
orbit average to all bad layers simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HigherWeilNormalized
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction CubicWeilFinite HomogeneousDiscriminant
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)

local instance badCountFiveAction : MulAction (GroupFive K) (Fin (49+1) → K) := PfaffianAdelicAction.action K

include hInv hB in
theorem bad_count_five (hW : WeilPGL2Input K) (D : ∀ q : Class K, CoverFive q) (ε : ℝ)
    (k : ℕ) (hLow : LowFive K)
    (hExc : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
    (q : Class K) (t : Data 50 K) (h : ∀ v (y : Fin 50 → LocalField v), beta q v • y = twist t v y)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (hS : ∀ v ∈ S, 1 ≤ coeffOrder v (u:K))
    (hc : ∀ y, integralFive q y → ∃ z : Fin 50 → 𝓞 K, ∀ i, (z i:K) = (u:K)*y i)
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
    (F : Set (PfaffianWeilBeta.Arch K)) (hF : IsFundamentalDomain (gammaFive q) F (gauge K))
    (r : PfaffianWeilBeta.Arch K) (L B A : ℝ) (T : Finset (Pair K))
    (hT : ∀ (p : Pair K) (y : Fin 50 → 𝓞 K) (hd : (pfaffianScaledDiscriminantData hD).eval y ≠ 0),
      (pfaffianActualInvariantPair hD N₀).pairOfVector y hd = twistPair (clearingFiveUnit u hu ^ 2) p →
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      (((pfaffianScaledDiscriminantData hD).badIdeal y).val.absNorm:ℝ) ≤ L →
      (Z^b < (((pfaffianScaledDiscriminantData hD).squareDiscIdeal y).absNorm:ℝ) ∨
        p ∈ tested hC U c X Z ∧ (rationalTorsionException 5 (pairClass p) ∨
          p ∈ omitted hC 5 U c S b X Z)) → p ∈ T)
    (hP : ∀ p ∈ T, Finite (modelOrbits (rationalFive q) (badPredicateFive hD N₀ q u p L)) ∧
      (Nat.card (modelOrbits (rationalFive q) (badPredicateFive hD N₀ q u p L)):ℝ) ≤ A)
    (hbox : ∀ g ∈ bodyCoreFive D Z ε q, ∀ j y,
      embedding y ∈ windowFive r g (pivotFive K) (cutDomain (chosenContent c) Z f none) j →
      ∀ z : Fin 50 → 𝓞 K, (∀ i, (z i:K) = (u:K)*y i) → ∀ i, z i ∈ integralArchBox B)
    (P : Finset (GlobalTwistedVectors (twist t))) :
    let E := (pfaffianScaledDiscriminantData hD).largeBadIdealBox (K:=K) B L ∪
      {a : Fin 50 → 𝓞 K | (∀ i, a i ∈ integralArchBox B) ∧ fiveException a}
    let W := fun g => P.filter (badWindow (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t
      (fun v => localFive v hD N₀ (chosenContent c))
      (fun j l => windowFive r g (pivotFive K) (cutDomain (chosenContent c) Z f (some l)) j)
      (fun j => windowFive r g (pivotFive K) (cutDomain (chosenContent c) Z f none) j) (Z^b) x)
    E.Finite → ∃ v : PfaffianWeilBeta.Arch K → ℝ≥0∞, Measurable v ∧
      (∀ g ∈ F ∩ bodyCoreFive D Z ε q, ((W g).card:ℝ≥0∞) ≤ v g) ∧
      (∫⁻ g in F ∩ bodyCoreFive D Z ε q,v g ∂gauge K) ≤ (Fintype.card (LayerFive K):ℝ≥0∞)*
        ((E.ncard:ℝ≥0∞)*gauge K F + (T.card:ℝ≥0∞)*ENNReal.ofReal A*
          ((5^Module.finrank ℚ K:ℕ):ℝ≥0∞)*gauge K (pivotFive K)⁻¹) := by
  intro E W he
  choose y hy using (fun z : GlobalTwistedVectors (twist t) => hc z.val (recover_integral_five q t h z).choose)
  have hi : Function.Injective y := by
    intro z z' hz
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ hu ((hy z i).symm.trans ((congrArg (fun a => (a i:K)) hz).trans (hy z' i)))
  refine bad_average_five hInv hD N₀ hB hW q F hF _ r u L A T hP Subtype.val Subtype.val_injective y hi E he W ?_
  intro g hg z hz
  have hh := (Finset.mem_filter.mp hz).2
  obtain ⟨j,hj⟩ := hh.1
  exact bad_point_five hInv hD N₀ hB hC U c S b X Z q t h u hu hS k hLow hExc hcontent x ht f hTest r g L B T hT
    z hh _ (hy z) (hbox g hg.2 j _ hj _ (hy z))

variable {d : ℕ} {β η : ℝ}

theorem bad_pairs_five (q : Class K) (u : 𝓞 K) (hu : (u:K) ≠ 0) (A : ℝ)
    (hO : ∀ (p : Pair K) (P : (Fin 50 → K) → Prop) (Z L : ℝ), 0 < Z → 0 ≤ L →
      (∀ x, P x → integralFive q x ∧ invFive hD N₀ x 0 = p.val.1 ∧ invFive hD N₀ x 1 = p.val.2) →
      (∀ x, P x → ∀ z : Fin 50 → 𝓞 K, (∀ j, (z j:K) = (u:K)*x j) →
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval z))) ≤ Z ∧
        (((pfaffianScaledDiscriminantData hD).badIdeal z).val.absNorm:ℝ) ≤ L) →
      Finite (modelOrbits (rationalFive q) P) ∧ (Nat.card (modelOrbits (rationalFive q) P):ℝ) ≤
        A * L^d * Z^η)
    (Z B : ℝ) (hZ : 0 < Z) (hB : 0 < B) (t : Finset (Pair K))
    (ht : ∀ (p : Pair K) (y : Fin 50 → 𝓞 K) (hd : (pfaffianScaledDiscriminantData hD).eval y ≠ 0),
      (pfaffianActualInvariantPair hD N₀).pairOfVector y hd = twistPair (clearingFiveUnit u hu ^ 2) p →
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval y))) ≤ B*Z) :
    ∀ p ∈ t.filter (fun p => quarticShellSlice (chosenContent c) Z (archPairOf p)),
      Finite (modelOrbits (rationalFive q) (badPredicateFive hD N₀ q u p (Z^β))) ∧
          (Nat.card (modelOrbits (rationalFive q) (badPredicateFive hD N₀ q u p (Z^β))):ℝ) ≤
            A*(Z^β)^d*(B*Z)^η := by
  intro p hp
  apply hO p _ _ _ (by positivity) (by positivity)
  · exact fun x hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩
  intro x hx y hy
  have hd : (pfaffianScaledDiscriminantData hD).eval y ≠ 0 := by
    have hdisc : (pfaffianScaledDiscriminantData hD).eval x = 6^12 * (shortCurve p).Δ := by
      rw [(pfaffianActualInvariantPair hD N₀).eval_formula,shortCurve_discriminant,←hx.2.1,←hx.2.2.1]
      simp only [invFive,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    intro hn
    have h₁ := clearing_eval (pfaffianScaledDiscriminantData hD) u x y hy
    rw [hn,map_zero,hdisc] at h₁
    exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) h₁.symm
  have heq := cleared_pair_five hD N₀ u hu x y hd hy p ⟨hx.2.1,hx.2.2.1⟩
  exact ⟨ht p y hd heq (Finset.mem_filter.mp hp).2,hx.2.2.2 y hy⟩

end SelmerRank.HigherRecord
