import SelmerRank.HigherBadRepresentativeFour
import SelmerRank.HigherRecoverTest

/-! Average any finite family of bad beta points on the actual quartic
layers, with a common ideal bound for the small-bad orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField MeasureTheory MulAction Set
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HigherWeilNormalized
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction CubicWeilFinite HomogeneousDiscriminant
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]

def badPredicateFour (q : Class K) (u : 𝓞 K) (p : Pair K) (L : ℝ) (x : Fin 20 → K) :=
  integralFour q x ∧ invFour x 0 = p.val.1 ∧ invFour x 1 = p.val.2 ∧
    ∀ z : Fin 20 → 𝓞 K, (∀ i, (z i:K) = (u:K)*x i) →
      ((quadricDeltaStarData.badIdeal z).val.absNorm:ℝ) ≤ L

theorem bad_average_four (hW : WeilPGL2Input K) (q : Class K)
    (F : Set (QuadricWeilBeta.Arch K)) (hF : IsFundamentalDomain (gammaFour q) F (gauge K))
    (B : Set (QuadricWeilBeta.Arch K)) (h : BranchFour K → QuadricWeilBeta.Arch K)
    (u : 𝓞 K) (L A : ℝ) (t : Finset (Pair K))
    (hP : ∀ p ∈ t, Finite (modelOrbits (rationalFour q) (badPredicateFour q u p L)) ∧
      (Nat.card (modelOrbits (rationalFour q) (badPredicateFour q u p L)):ℝ) ≤ A)
    {Y : Type} (y : Y → Fin 20 → K) (hy : Function.Injective y)
    (z : Y → Fin 20 → 𝓞 K) (hz : Function.Injective z)
    (E : Set (Fin 20 → 𝓞 K)) (hE : E.Finite)
    (S : QuadricWeilBeta.Arch K → Finset Y)
    (hS : ∀ g ∈ F ∩ B, ∀ x ∈ S g, z x ∈ E ∨ ∃ j : LayerFour K, ∃ p ∈ t,
      archRegular (archPairOf p) ∧ mixedPair (archPairOf p) ∈ tupleBase j.1.1 ∧
      badPredicateFour q u p L (y x) ∧ ∃ w ∈ pivotFour K,
      embedding (y x) = vectorCoords (g • (w • (h j.1 • sectionAt (sectionsFour j.1.1 j.1.2) (archPairOf p)))) ) :
    ∃ f : QuadricWeilBeta.Arch K → ℝ≥0∞, Measurable f ∧
      (∀ g ∈ F ∩ B, ((S g).card:ℝ≥0∞) ≤ f g) ∧
      (∫⁻ g in F ∩ B, f g ∂gauge K) ≤ (Fintype.card (LayerFour K):ℝ≥0∞)*
        ((E.ncard:ℝ≥0∞)*gauge K F + (t.card:ℝ≥0∞)*ENNReal.ofReal A*
          (↑(∑ σ : ArchSectionLabels K,branchCount σ):ℝ≥0∞)*gauge K (pivotFour K)⁻¹) := by
  let := gauge_haar hW
  let σ : ArchSectionLabels K := fun _ => true
  let : Nonempty (LayerFour K) := ⟨⟨⟨σ,fun v => ⟨false,by simp [archLabelAllowed]⟩⟩,⟨0,branch_pos σ⟩⟩⟩
  let : Countable (gammaFour q) := by
    let := gamma_discrete (K:=K) (beta q)
    exact countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  let t' := t.filter fun p => archRegular (archPairOf p)
  let P (j : LayerFour K) (p : Pair K) (a : Fin 20 → K) :=
    badPredicateFour q u p L a ∧ embed a ∈ MulAction.orbit (QuadricWeilBeta.Arch K) (badRepresentativeFour h j.1 p)
  have hP' (j : LayerFour K) (p : Pair K) (hp : p ∈ t') :
      Finite (modelOrbits (rationalFour q) (P j p)) ∧
        (Nat.card (modelOrbits (rationalFour q) (P j p)):ℝ) ≤ A := by
    obtain ⟨hf,hc⟩ := hP p (Finset.mem_filter.mp hp).1
    let := hf
    let i (x : modelOrbits (rationalFour q) (P j p)) : modelOrbits (rationalFour q) (badPredicateFour q u p L) :=
      Quotient.mk _ ⟨x.out.val,x.out.property.1⟩
    have hi : Function.Injective i := by
      intro a b he
      have h' := Quotient.exact he
      rw [←Quotient.out_eq a,←Quotient.out_eq b]
      exact Quotient.sound h'
    exact ⟨Finite.of_injective i hi,(Nat.cast_le.mpr (Nat.card_le_card_of_injective i hi)).trans hc⟩
  have hm (a x : Fin 20 → K) (hx : a ∈ MulAction.orbit (rationalFour q) x) :
      embed a ∈ MulAction.orbit (gammaFour q) (embed x) := by
    obtain ⟨g,rfl⟩ := hx
    exact ⟨groupFour q g,(embed_betaFour q g x).symm⟩
  obtain ⟨f,hf,hc,hh⟩ := bad_layer_average (gammaFour q) (gauge K) hF (rationalFour q) t' P A hP'
    (fun j p => badRepresentativeFour h j.1 p) _ (fun j p hp =>
      bad_representative_bound_four h j.1 p (Finset.mem_filter.mp hp).2)
    (pivotFour K) pivot_four.1.measurableSet embed embed_injective hm
    (fun _ _ _ _ hx => hx.2) y hy z hz E hE B S (by
      intro g hg x hx
      rcases hS g hg x hx with he|⟨j,p,hp,hr,ht,ha,w,hw,hw'⟩
      · exact Or.inl he
      rw [←coords_embed] at hw'
      have hv := vectorCoords_injective hw'
      have heq : badRepresentativeFour h j.1 p = _ := ite_eq_left ht
      refine Or.inr ⟨j,p,Finset.mem_filter.mpr ⟨hp,hr⟩,⟨ha,?_⟩,w,hw,?_⟩
      · rw [heq]
        exact ⟨g*w,by dsimp only; rw [mul_smul,←hv]⟩
      · rw [heq]
        exact hv)
  refine ⟨f,hf,hc,hh.trans ?_⟩
  apply mul_le_mul_right
  exact add_le_add le_rfl (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
    (Nat.cast_le.mpr (Finset.card_filter_le t (fun p => archRegular (archPairOf p)))) _) _) _)

end SelmerRank.HigherRecord
