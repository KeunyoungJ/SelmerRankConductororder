import SelmerRank.HigherFieldPivot
import SelmerRank.HigherVKGoals
import SelmerRank.HigherWeilHeightComparison

/-! The conditional fixed-field inequality for the base-changed graph.
The Weil errors are uniform in the tuple and the place is fixed before
the dimension and approximation parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

def graphPointK (x : Fin n → K) (hx : affine x ≠ 0) : fieldGraph K n :=
  fieldGraphLift x hx (IsLocalRing.closedPoint K)

def graphHeightK (w : ProjectiveWeight) (x : Fin n → K) (hx : affine x ≠ 0) : ℝ :=
  (Module.finrank ℚ K:ℝ) * absoluteDifferenceHeight (atlas n) (w.bundle n).difference
    (pullback.fst (toSpec n) (fieldProjection K) (graphPointK x hx))

theorem graph_height_K (w : ProjectiveWeight) (x : Fin n → K) (hx : affine x ≠ 0) :
    graphHeightK w x hx = fieldDifferenceHeight (w.bundle n).difference (fieldGraphMorphism x hx) := by
  change (Module.finrank ℚ K:ℝ) * absoluteDifferenceHeight (atlas n) (w.bundle n).difference
    ((fieldGraphLift x hx ≫ pullback.fst _ _) (IsLocalRing.closedPoint K)) = _
  rw [absolute_height_mul_degree,field_graph_lift]

def GraphVojtaK (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ v₀ : FinitePrime K, ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ τ : ℚ, 0 < τ → ∃ (Z : Set (fieldGraph K n)) (C : ℝ),
      IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (x : Fin n → K) (hx : affine x ≠ 0), graphPointK x hx ∉ Z →
        graphHeightK ((Conductor.Diagonal.Graph.logWeight n).tensor diagonalWeight) x hx ≤
          fieldFullCount v₀ x hx + (τ:ℝ)*graphHeightK baseWeight x hx + C


def graphData (v₀ : FinitePrime K) (n : ℕ) [NeZero n] : DiagonalData K n v₀ where
  W := PrimeSpectrum (MvPolynomial (Fin n) K)
  topology := inferInstance
  U := Set.univ
  openU := isOpen_univ
  lift := Subtype.val
  continuousLift := continuous_subtype_val
  denseLift := by
    apply Function.Surjective.denseRange
    exact fun y => ⟨⟨y,trivial⟩,rfl⟩
  point x _ := affinePrime x
  liftPoint _ _ _ := rfl
  logHeight := graphHeightK ((Conductor.Diagonal.Graph.logWeight n).tensor diagonalWeight)
  baseHeight := graphHeightK baseWeight
  count := fieldFullCount v₀

theorem graph_data_comparison (v₀ : FinitePrime K) (n : ℕ) [NeZero n] :
    (graphData v₀ n).comparison := by
  apply field_data_comparison _ (fun _ _ => rfl) 0 0
  intro x hx _ _
  dsimp only [graphData]
  rw [field_graph_lift,graph_height_K,graph_height_K,add_zero,add_zero]
  exact ⟨le_rfl,le_rfl⟩


theorem graph_v_k (h : GraphVojtaK K) : DiagonalVojta K := by
  obtain ⟨v₀,h⟩ := h
  refine ⟨v₀,fun n _ hn => ⟨graphData v₀ n,graph_data_comparison _ _,fun τ hτ => ?_⟩⟩
  obtain ⟨Z,C,hZ,hp,he⟩ := h n hn τ hτ
  let p : Pivot n := ⟨0,⟨1,by omega⟩,by simp [Fin.ext_iff]⟩
  obtain ⟨f,hf,hf'⟩ := field_pivot_exceptional p (by omega) Z hZ hp
  let B := PrimeSpectrum.basicOpen f
  have hb : (B : Set (PrimeSpectrum (MvPolynomial (Fin n) K))).Nonempty := by
    refine ⟨⟨⊥,inferInstance⟩,?_⟩
    exact (PrimeSpectrum.mem_basicOpen _ _).mpr (by simpa using hf)
  have hproper : (B : Set (PrimeSpectrum (MvPolynomial (Fin n) K)))ᶜ ≠ Set.univ := by
    obtain ⟨u,hu⟩ := hb
    exact fun e => (show u ∈ (B : Set (PrimeSpectrum (MvPolynomial (Fin n) K)))ᶜ from
      e.symm ▸ Set.mem_univ u) hu
  refine ⟨(B : Set (PrimeSpectrum (MvPolynomial (Fin n) K)))ᶜ,C,B.isOpen.isClosed_compl,
    hproper,fun x hx hne => ?_⟩
  have hd : eval x f ≠ 0 := (PrimeSpectrum.mem_basicOpen f (affinePrime x)).mp (not_not.mp hne)
  exact he x hx (hf' x hx hd)


open HigherSiegel OneSidedRank HigherWeilLattice CubicWeilUnfold QuarticPoint
open HigherWeilNormalized HigherLocalComparison HigherLocalModels WeilPairAdmissible QuarticComparison

section Relative
variable {K : Type} [Field K] [NumberField K]
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hW : WeilPGL2Input K) (hA : GraphVojtaK K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (h₂ : OrrSL K 1) (h₄ : OrrSL K 3) (h₅ : OrrSL K 4)
    (hMattuck : MattuckInput K)
    (hFive : FisherFiveFormula K)
    (hBrauer : BrauerRestrictionInput K)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellFiniteInput R)

include H hW hA hR hP hred hI hf hBW h₂ h₄ h₅ hMattuck hFive hBrauer hGood hKT in
theorem relative_rank_of_graph_VK (hArch : KramerTunnellArchInput K)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal (rootFamily R) := by
  exact relative_rank_of_fisher_formula_of_VK R H hW (graph_v_k hA) hR hP hred hI C hf hBW
    h₂ h₄ h₅ hMattuck hFive hBrauer hGood hKT hArch hK hGM

end Relative

end SelmerRank.HigherRecord
