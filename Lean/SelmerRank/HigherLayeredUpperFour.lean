import SelmerRank.HigherArchShellTest
import SelmerRank.HigherWindowUpper
import SelmerRank.HigherRetainedSample

/-! Assemble the actual multiplicity layers into the dyadic upper for
level 4, conditional on the retained representatives and their archimedean orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))


def RetainedModelsFour (b : ℝ) :=
  ∀ c X Z, 0 < X → 2 ≤ Z →
    let I := Retained hC 4 U c (T c) b X Z
    ∃ x : I → Fin 20 → K,
      (∀ i, invFour (x i) 0 = i.1.val.val.1 ∧ invFour (x i) 1 = i.1.val.val.2) ∧
      (∀ i v, solubleFour (model (x i) v)) ∧
      (∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
      (∀ i, exactFour (x i)) ∧
      (∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j) ∧
      (∀ i, Nat.card (stabilizer (GroupFour K) (x i)) = 1) ∧
      ∀ i, ∃ s : BranchFour K, mixedPair (archPairOf i.1.val) ∈ tupleBase s.1 ∧
          let r := sectionAt (sectionsFour s.1 s.2) (archPairOf i.1.val)
        (branchCount s.1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) r)) ∧
        ∃ g : QuadricWeilBeta.Arch K, g • r = embed (x i)

theorem layered_upper_four [Fintype (Class K)]
    (hW : WeilPGL2Input K) (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (hBW : BarroeroWidmerProjectionInput) (k : ℕ) (hk : 0 < k)
    (D : ∀ q : Class K, CoverFour q)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 20 k → ArchPair K → ℝ)
    (b ε t : ℝ) (hs : WindowPowers 20 24 (Module.finrank ℚ K) k b ε t)
    (hp : ∀ c : ClassGroup (𝓞 K), WindowPrecision quadricDeltaStarData (fun v => localFour v (chosenContent c)) k)
    (hsel : ∀ c X Z, 0 < X → SelectedFour hC U c (T c) b X Z k (cut k (invFour) (f c X)))
    (htest : JointShellTest (D:=quadricDeltaStarData) T (fun a v => localFour v a) QuadricWeilCalibration.sectionJacobian 4 k f L)
    (hmodels : RetainedModelsFour hC U T b) :
    OneSidedRank.RawUpper hC 4 U := by
  obtain ⟨H,hH,h,hr⟩ := common_four_radius (K:=K)
  obtain ⟨m,n,F,hF,p,he,hV⟩ := parameter_four hW h f (parameter_region (G:=QuadricWeilBeta.Arch K) f htest.1)
  let a := fun j : LayerFour K => (branchCount j.1.1:ℝ)⁻¹
  have ha : ∀ j, 0 ≤ a j := fun _ => by unfold a; positivity
  refine window_upper_four hC U T hW hU hA hS hred hI C hf L hL H hH hBW a ha k hk
    D (pivotFour K) pivot_four.1 pivot_four.2 F hF (fun c X => cut k (invFour) (f c X)) b ε t hs hp hsel ?_
  intro c X Z hX hZ
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  obtain ⟨x,hx,hsol,hl,hex,hd,hrat,hm⟩ := hmodels c X Z hX hZ
  let I := Retained hC 4 U c (T c) b X Z
  choose s hσ hc u hu using hm
  let r := fun i : I => h c Z (s i) • sectionAt (sectionsFour (s i).1 (s i).2) (archPairOf i.1.val)
  have hcard (i : I) : branchCount (s i).1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) (r i)) := by
    rw [section_stabilizer]
    exact hc i
  have hsample (i : I) := (retained_sample hC c X Z 4 U (T c) b i).1
  refine ⟨x,r,fun i => u i * (h c Z (s i))⁻¹,fun i => by rw [mul_smul,inv_smul_smul]; exact hu i,
    hx,hsol,hl,hex,hd,fun i => Nat.finite_of_card_ne_zero (Nat.ne_of_gt
      (lt_of_lt_of_le (branch_pos _) (hcard i))),hrat,
    fun i => hr c Z hz (s i) _ (hsample i) (hσ i),fun q g _ => ?_⟩
  let B := {z | quarticShellSlice (chosenContent c) Z z}
  let p₀ := fun j => p (c,X,Z,g,none) j
  let p₁ := fun j l => p (c,X,Z,g,some l) j
  have h₀ (j) : region F (p₀ j) = windowFour (h c Z) g (pivotFour K) B j := he _ _
  have h₁ (j l) : region F (p₁ j l) =
      windowFour (h c Z) g (pivotFour K) {z ∈ B | f c X l z = 1} j := he _ _
  have hreg : ∀ z ∈ B, archRegular z := fun _ hz => hz.1.1
  refine ⟨p₁,p₀,fun j l => ?_,fun j y hy => ?_,fun y j hy => ?_,fun i y _ => ?_,
    fun y j l hy hsel' => ?_,?_⟩
  · rw [h₀,h₁]
    exact window_mono (sectionsFour j.1.1 j.1.2) (h c Z j.1) g _ _ (fun _ hz => ⟨hz.1.1,hz.2⟩)
  · rw [h₀] at hy
    exact layer_box_four _ _ _ _ _ (fun s z hz => hr c Z (by positivity) s z hz.1 hz.2) j y hy
  · rw [h₀] at hy
    exact (window_test_four _ _ _ _ hreg j y hy k (f c X)).1
  · simp_rw [h₀]
    exact layer_weight_four _ _ _ B (s i) _ ⟨hsample i,hσ i⟩ y (r i) rfl (hcard i)
  · rw [h₀] at hy
    rw [h₁]
    exact (window_test_four _ _ _ _ hreg j y hy k (f c X)).2 l hsel'
  · exact htest.2 _ a ha m n F _ c X Z hX hz p₁ (fun l => hV (c,X,Z,g,some l))

end SelmerRank.HigherRecord
