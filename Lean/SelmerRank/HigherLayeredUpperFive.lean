import SelmerRank.HigherArchShellTest
import SelmerRank.HigherWindowUpper
import SelmerRank.HigherRetainedSample

/-! Assemble the actual multiplicity layers into the dyadic upper for
level 5, conditional on the retained representatives and their archimedean orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

def RetainedModelsFive (b : ℝ) :=
  ∀ c X Z, 0 < X → 2 ≤ Z →
    let I := Retained hC 5 U c (T c) b X Z
    ∃ x : I → Fin 50 → K,
      (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) ∧
      (∀ i v, solubleFive (model (x i) v)) ∧
      (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
      (∀ i, exactFive (x i)) ∧
      (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) ∧
      (∀ i, Nat.card (stabilizer (GroupFive K) (x i)) = 1) ∧
      ∀ i, let r := sectionAt (sectionsFive K) (archPairOf i.1.val)
        (5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) r)) ∧
        ∃ g : PfaffianWeilBeta.Arch K, g • r = embed (x i)

theorem layered_upper_five [Fintype (Class K)] (hInv : FisherPfaffianRelativeInvariantInput)
    (hW : WeilPGL2Input K) (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (hBW : BarroeroWidmerProjectionInput) (k : ℕ) (hk : 0 < k)
    (D : ∀ q : Class K, CoverFive q)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → ArchPair K → ℝ)
    (b ε t : ℝ) (hs : WindowPowers 50 60 (Module.finrank ℚ K) k b ε t)
    (hp : ∀ c : ClassGroup (𝓞 K), WindowPrecision (pfaffianScaledDiscriminantData hD) (fun v => localFive v hD N₀ (chosenContent c)) k)
    (hsel : ∀ c X Z, 0 < X → SelectedFive hC U c (T c) b X Z k hD N₀ (cut k (invFive hD N₀) (f c X)))
    (htest : JointShellTest (D:=pfaffianScaledDiscriminantData hD) T (fun a v => localFive v hD N₀ a) PfaffianWeilSection.sectionJacobian 5 k f L)
    (hmodels : RetainedModelsFive hC U T hD N₀ b) :
    OneSidedRank.RawUpper hC 5 U := by
  obtain ⟨H,hH,h,hr⟩ := common_five_radius (K:=K)
  obtain ⟨m,n,F,hF,p,he,hV⟩ := parameter_five hW h f (parameter_region (G:=PfaffianWeilBeta.Arch K) f htest.1)
  let a := fun j : LayerFive K => ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹
  have ha : ∀ j, 0 ≤ a j := fun _ => by unfold a; positivity
  refine window_upper_five hC U T hW hU hA hS hred hI C hf L hL H hH hBW a ha k hk
    hInv hD N₀ D (pivotFive K) pivot_five.1 pivot_five.2 F hF (fun c X => cut k (invFive hD N₀) (f c X)) b ε t hs hp hsel ?_
  intro c X Z hX hZ
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  obtain ⟨x,hx,hsol,hl,hex,hd,hrat,hm⟩ := hmodels c X Z hX hZ
  let I := Retained hC 5 U c (T c) b X Z
  choose hc u hu using hm
  let r := fun i : I => h c Z • sectionAt (sectionsFive K) (archPairOf i.1.val)
  have hcard (i : I) : 5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) (r i)) := by
    rw [section_stabilizer]
    exact hc i
  have hsample (i : I) := (retained_sample hC c X Z 5 U (T c) b i).1
  refine ⟨x,r,fun i => u i * (h c Z )⁻¹,fun i => by rw [mul_smul,inv_smul_smul]; exact hu i,
    hx,hsol,hl,hex,hd,fun i => Nat.finite_of_card_ne_zero (Nat.ne_of_gt
      (lt_of_lt_of_le (by positivity) (hcard i))),hrat,
    fun i => hr c Z hz _ (hsample i) ,fun q g _ => ?_⟩
  let B := {z | quarticShellSlice (chosenContent c) Z z}
  let p₀ := fun j => p (c,X,Z,g,none) j
  let p₁ := fun j l => p (c,X,Z,g,some l) j
  have h₀ (j) : region F (p₀ j) = windowFive (h c Z) g (pivotFive K) B j := he _ _
  have h₁ (j l) : region F (p₁ j l) =
      windowFive (h c Z) g (pivotFive K) {z ∈ B | f c X l z = 1} j := he _ _
  have hreg : ∀ z ∈ B, archRegular z := fun _ hz => hz.1.1
  refine ⟨p₁,p₀,fun j l => ?_,fun j y hy => ?_,fun y j hy => ?_,fun i y _ => ?_,
    fun y j l hy hsel' => ?_,?_⟩
  · rw [h₀,h₁]
    exact window_mono (sectionsFive K) (h c Z) g _ _ (fun _ hz => hz.1)
  · rw [h₀] at hy
    exact layer_box_five _ _ _ _ _ (hr c Z hz) j y hy
  · rw [h₀] at hy
    exact (window_test_five hInv hD N₀ _ _ _ _ hreg j y hy k (f c X)).1
  · simp_rw [h₀]
    exact layer_weight_five _ _ _ B _ (hsample i) y (r i) rfl (hcard i)
  · rw [h₀] at hy
    rw [h₁]
    exact (window_test_five hInv hD N₀ _ _ _ _ hreg j y hy k (f c X)).2 l hsel'
  · exact htest.2 _ a ha m n F _ c X Z hX hz p₁ (fun l => hV (c,X,Z,g,some l))

end SelmerRank.HigherRecord
