import SelmerRank.HigherBadAverage
import SelmerRank.HigherArchExactCard
import SelmerRank.HigherBadEstimateFive
import SelmerRank.HigherRecoverTest

/-! Average any finite family of bad beta points on the actual pfaffian
layers, with a common ideal bound for the small-bad orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField MeasureTheory MulAction Set
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HigherWeilNormalized
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction CubicWeilFinite HomogeneousDiscriminant
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable {K : Type} [Field K] [NumberField K]

def badPredicateFive (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (q : Class K) (u : 𝓞 K) (p : Pair K) (L : ℝ) (x : Fin 50 → K) :=
  integralFive q x ∧ invFive hD N₀ x 0 = p.val.1 ∧ invFive hD N₀ x 1 = p.val.2 ∧
    ∀ z : Fin 50 → 𝓞 K, (∀ i, (z i:K) = (u:K)*x i) →
      (((pfaffianScaledDiscriminantData hD).badIdeal z).val.absNorm:ℝ) ≤ L

theorem bad_average_five (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit) (hW : WeilPGL2Input K) (q : Class K)
    (F : Set (PfaffianWeilBeta.Arch K)) (hF : IsFundamentalDomain (gammaFive q) F (gauge K))
    (B : Set (PfaffianWeilBeta.Arch K)) (h : PfaffianWeilBeta.Arch K)
    (u : 𝓞 K) (L A : ℝ) (t : Finset (Pair K))
    (hP : ∀ p ∈ t, Finite (modelOrbits (rationalFive q) (badPredicateFive hD N₀ q u p L)) ∧
      (Nat.card (modelOrbits (rationalFive q) (badPredicateFive hD N₀ q u p L)):ℝ) ≤ A)
    {Y : Type} (y : Y → Fin 50 → K) (hy : Function.Injective y)
    (z : Y → Fin 50 → 𝓞 K) (hz : Function.Injective z)
    (E : Set (Fin 50 → 𝓞 K)) (hE : E.Finite)
    (S : PfaffianWeilBeta.Arch K → Finset Y)
    (hS : ∀ g ∈ F ∩ B, ∀ x ∈ S g, z x ∈ E ∨ ∃ _j : LayerFive K, ∃ p ∈ t,
      archRegular (archPairOf p) ∧
      badPredicateFive hD N₀ q u p L (y x) ∧ ∃ w ∈ pivotFive K,
      embedding (y x) = vectorCoords (g • (w • (h • sectionAt (sectionsFive K) (archPairOf p)))) ) :
    ∃ f : PfaffianWeilBeta.Arch K → ℝ≥0∞, Measurable f ∧
      (∀ g ∈ F ∩ B, ((S g).card:ℝ≥0∞) ≤ f g) ∧
      (∫⁻ g in F ∩ B, f g ∂gauge K) ≤ (Fintype.card (LayerFive K):ℝ≥0∞)*
        ((E.ncard:ℝ≥0∞)*gauge K F + (t.card:ℝ≥0∞)*ENNReal.ofReal A*
          ((5^Module.finrank ℚ K:ℕ):ℝ≥0∞)*gauge K (pivotFive K)⁻¹) := by
  let := gauge_haar hW
  let : Nonempty (LayerFive K) := ⟨⟨0,by positivity⟩⟩
  let : Countable (gammaFive q) := by
    let := gamma_discrete (K:=K) (beta q)
    exact countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  let t' := t.filter fun p => archRegular (archPairOf p)
  let P (j : LayerFive K) (p : Pair K) (a : Fin 50 → K) :=
    badPredicateFive hD N₀ q u p L a ∧ embed a ∈ MulAction.orbit (PfaffianWeilBeta.Arch K) ((h • sectionAt (sectionsFive K) (archPairOf p)))
  have hP' (j : LayerFive K) (p : Pair K) (hp : p ∈ t') :
      Finite (modelOrbits (rationalFive q) (P j p)) ∧
        (Nat.card (modelOrbits (rationalFive q) (P j p)):ℝ) ≤ A := by
    obtain ⟨hf,hc⟩ := hP p (Finset.mem_filter.mp hp).1
    let := hf
    let i (x : modelOrbits (rationalFive q) (P j p)) : modelOrbits (rationalFive q) (badPredicateFive hD N₀ q u p L) :=
      Quotient.mk _ ⟨x.out.val,x.out.property.1⟩
    have hi : Function.Injective i := by
      intro a b he
      have h' := Quotient.exact he
      rw [←Quotient.out_eq a,←Quotient.out_eq b]
      exact Quotient.sound h'
    exact ⟨Finite.of_injective i hi,(Nat.cast_le.mpr (Nat.card_le_card_of_injective i hi)).trans hc⟩
  have hm (a x : Fin 50 → K) (hx : a ∈ MulAction.orbit (rationalFive q) x) :
      embed a ∈ MulAction.orbit (gammaFive q) (embed x) := by
    obtain ⟨g,rfl⟩ := hx
    exact ⟨groupFive q g,(embed_betaFive q g x).symm⟩
  obtain ⟨f,hf,hc,hh⟩ := bad_layer_average (gammaFive q) (gauge K) hF (rationalFive q) t' P A hP'
    (fun _ p => h • sectionAt (sectionsFive K) (archPairOf p)) _ (fun _ p hp => by
      have hs := (section_stabilizer _ h).trans
        (pfaffian_section_card_exact hInv hD N₀ hB _ (Finset.mem_filter.mp hp).2)
      exact ⟨Nat.finite_of_card_ne_zero (hs.symm ▸ (by positivity : 5^Module.finrank ℚ K ≠ 0)),
        Nat.cast_le.mpr hs.le⟩)
    (pivotFive K) pivot_five.1.measurableSet embed embed_injective hm
    (fun _ _ _ _ hx => hx.2) y hy z hz E hE B S (by
      intro g hg x hx
      rcases hS g hg x hx with he|⟨j,p,hp,hr,ha,w,hw,hw'⟩
      · exact Or.inl he
      rw [←coords_embed] at hw'
      have hv := vectorCoords_injective hw'
      exact Or.inr ⟨j,p,Finset.mem_filter.mpr ⟨hp,hr⟩,⟨ha,⟨g*w,by dsimp only; rw [mul_smul,←hv]⟩⟩,w,hw,hv⟩)
  refine ⟨f,hf,hc,hh.trans ?_⟩
  apply mul_le_mul_right
  exact add_le_add le_rfl (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
    (Nat.cast_le.mpr (Finset.card_filter_le t (fun p => archRegular (archPairOf p)))) _) _) _)

end SelmerRank.HigherRecord
