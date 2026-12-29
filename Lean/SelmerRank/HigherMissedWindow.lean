import SelmerRank.HigherRecoverWindow
import SelmerRank.HigherRecoverTest
import SelmerRank.HigherMissedClass
import SelmerRank.HigherBadEstimateFour
import SelmerRank.HigherBadEstimateFive

/-! Recover the actual shell pair and the exceptional source of every
bad lattice point, retaining a layer witness for orbit averaging. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open CubicWeilFinite HigherLocalModels HigherWeilLattice QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))
    (b X Z : ℝ) (k : ℕ)

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

local instance missedFourAction : MulAction (GroupFour K) (Fin (19+1) → K) :=
  QuadricAdelicAction.action K

theorem bad_window_four (hLow : LowFour K)
    (hS : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
    (q : Class K) (t : Data 20 K) (h : ∀ v (u : Fin 20 → LocalField v), beta q v • u = twist t v u)
    (x : Retained hC 4 U c S b X Z → Fin 20 → K)
    (ht : ∀ i, ∃ u : GroupFour (AlgebraicClosure K), Transporter (actualTranslationFour (shortCurve i.1.val))
      (retainedCocycle 4 hC U c S b X Z i) (x i) u)
    (f : Labels K 20 k → ArchPair K → ℝ)
    (hTest : ∀ (p : Pair K) (z : GlobalTwistedVectors (twist t)),
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) →
      (invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2) →
      f (labels quadricDeltaStarData k (globalRecord t z)
        (S ∪ quadricDeltaStarData.activePrimes S (globalRecord t z))) (archPairOf p) = 1 →
      p ∈ tested hC U c X Z)
    (r : BranchFour K → QuadricWeilBeta.Arch K) (g : QuadricWeilBeta.Arch K)
    (W : Set (QuadricWeilBeta.Arch K))
    (z : GlobalTwistedVectors (twist t))
    (hz : badWindow (R:=GroupFour K) quadricDeltaStarData S k t (fun v => localFour v (chosenContent c))
      (fun j l => windowFour r g W (cutDomain (chosenContent c) Z f (some l)) j)
      (fun j => windowFour r g W (cutDomain (chosenContent c) Z f none) j) (Z^b) x z) :
    ∃ j : LayerFour K, ∃ p : Pair K,
      quarticShellSlice (chosenContent c) Z (archPairOf p) ∧
      (invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2) ∧
      mixedPair (archPairOf p) ∈ tupleBase j.1.1 ∧
      (∃ w ∈ W, embedding z.val = vectorCoords
        (g • (w • (r j.1 • sectionAt (sectionsFour j.1.1 j.1.2) (archPairOf p))))) ∧
      (Z^b < size quadricDeltaStarData S (globalRecord t z)
          (quadricDeltaStarData.activePrimes S (globalRecord t z)) ∨
        p ∈ tested hC U c X Z ∧
          (rationalTorsionException 4 (pairClass p) ∨ p ∈ omitted hC 4 U c S b X Z ∨
            ∃ a : SelmerClasses (shortCurve p) 4, addOrderOf a ≠ 4 ∧
              ∃ u : TorsionCocycle (shortCurve p) 4, cocycleClass u = a.val ∧
                ∃ v, Transporter (actualTranslationFour (shortCurve p)) u z.val v)) := by
  rcases hz.2 with hl|⟨hw,⟨j,hj⟩,ho⟩
  · obtain ⟨j,hj⟩ := hz.1
    obtain ⟨p,hp,he,hs,hu⟩ := recover_window_four _ (cut_domain_regular _ _ _ _) _ _ _ _ _ hj
    exact ⟨j,p,he,hp,hs,hu,Or.inl hl⟩
  obtain ⟨p,hp,he,hs,hu⟩ := recover_window_four _ (cut_domain_regular _ _ _ _) _ _ _ _ _ hj
  obtain ⟨ha,hsol⟩ := recover_four _ S hLow hS hcontent q t h Z p he.1 z hp hw
  have htest := hTest p z he.1 ha hp he.2
  have hu' := hu
  obtain ⟨w,_,hw'⟩ := hu'
  have harch := recover_arch_four j.1 (archPairOf p) (g*w*r j.1) z.val (by rw [mul_smul,mul_smul]; exact hw')
  exact ⟨j,p,he.1,hp,hs,hu,Or.inr ⟨htest,missed_class hC 4 U c S b X Z
    (fun p => actualTranslationFour (shortCurve p)) (fun _ => translation_base_injective)
    (fun p => translation_four_fixed _ (quadricTranslations (shortCurve p))) x ht p htest z.val ho
    (recover_selmer_four p z.val hp hsol harch)⟩⟩

end Four


section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 5000] archActionFive

local instance missedFiveAction : MulAction (GroupFive K) (Fin (49+1) → K) :=
  PfaffianAdelicAction.action K

theorem bad_window_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (hLow : LowFive K)
    (hS : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
    (q : Class K) (t : Data 50 K) (h : ∀ v (u : Fin 50 → LocalField v), beta q v • u = twist t v u)
    (x : Retained hC 5 U c S b X Z → Fin 50 → K)
    (ht : ∀ i, ∃ u : GroupFive (AlgebraicClosure K), Transporter (actualTranslationFive (shortCurve i.1.val))
      (retainedCocycle 5 hC U c S b X Z i) (x i) u)
    (f : Labels K 50 k → ArchPair K → ℝ)
    (hTest : ∀ (p : Pair K) (z : GlobalTwistedVectors (twist t)),
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) →
      (invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2) →
      f (labels (pfaffianScaledDiscriminantData hD) k (globalRecord t z)
        (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z))) (archPairOf p) = 1 →
      p ∈ tested hC U c X Z)
    (r : PfaffianWeilBeta.Arch K) (g : PfaffianWeilBeta.Arch K)
    (W : Set (PfaffianWeilBeta.Arch K))
    (z : GlobalTwistedVectors (twist t))
    (hz : badWindow (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t (fun v => localFive v hD N₀ (chosenContent c))
      (fun j l => windowFive r g W (cutDomain (chosenContent c) Z f (some l)) j)
      (fun j => windowFive r g W (cutDomain (chosenContent c) Z f none) j) (Z^b) x z) :
    ∃ _j : LayerFive K, ∃ p : Pair K,
      quarticShellSlice (chosenContent c) Z (archPairOf p) ∧
      (invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2) ∧
      (∃ w ∈ W, embedding z.val = vectorCoords
        (g • (w • (r • sectionAt (sectionsFive K) (archPairOf p))))) ∧
      (Z^b < size (pfaffianScaledDiscriminantData hD) S (globalRecord t z)
          ((pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z)) ∨
        p ∈ tested hC U c X Z ∧
          (rationalTorsionException 5 (pairClass p) ∨ p ∈ omitted hC 5 U c S b X Z ∨
            ∃ a : SelmerClasses (shortCurve p) 5, addOrderOf a ≠ 5 ∧
              ∃ u : TorsionCocycle (shortCurve p) 5, cocycleClass u = a.val ∧
                ∃ v, Transporter (actualTranslationFive (shortCurve p)) u z.val v)) := by
  rcases hz.2 with hl|⟨hw,⟨j,hj⟩,ho⟩
  · obtain ⟨j,hj⟩ := hz.1
    obtain ⟨p,hp,he,hu⟩ := recover_window_five _ (cut_domain_regular _ _ _ _) hInv hD N₀ _ _ _ _ _ hj
    exact ⟨j,p,he,hp,hu,Or.inl hl⟩
  obtain ⟨p,hp,he,hu⟩ := recover_window_five _ (cut_domain_regular _ _ _ _) hInv hD N₀ _ _ _ _ _ hj
  obtain ⟨ha,hsol⟩ := recover_five _ S hInv hD N₀ hLow hS hcontent q t h Z p he.1 z hp hw
  have htest := hTest p z he.1 ha hp he.2
  have hu' := hu
  obtain ⟨w,_,hw'⟩ := hu'
  have harch := recover_arch_five (archPairOf p) (g*w*r) z.val (by rw [mul_smul,mul_smul]; exact hw')
  exact ⟨j,p,he.1,hp,hu,Or.inr ⟨htest,missed_class hC 5 U c S b X Z
    (fun p => actualTranslationFive (shortCurve p)) (fun _ => translation_base_injective)
    (fun p => translation_five_fixed _ (pfaffianTranslations (shortCurve p))) x ht p htest z.val ho
    (recover_selmer_five p hInv hD N₀ hB z.val hp hsol harch)⟩⟩

end Five

end SelmerRank.HigherRecord
