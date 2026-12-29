import SelmerRank.HigherQuadricDisc
import SelmerRank.HigherIncrementFour
import SelmerRank.HigherRawActualFour

/-! Unit and cell comparisons at level four with the local
discriminant criterion proved on the residue pencil. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalComparison HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticComparison
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance] CoverFour.finite
variable {K : Type} [Field K] [NumberField K] [Fintype (Class K)]
    (hC : LocalConductorInput K)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hW : WeilPGL2Input K) (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : Class K, CoverFour q)
    (hMattuck : MattuckInput K)
    (hLine : StableLineInput K 4)

include hW hA hS hred hI hf hBW D hMattuck hLine in
theorem actual_cell_upper_four_direct (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c) :
    OneSidedRank.RawUpper hC 4 (fun X E => ind (actualCellInside R H Γ i X E)) :=
  cell_upper_four hC T hW hA hS hred hI C hf hBW D
    (fun c => quadric_local_shell _ _ hMattuck (low_four_direct)
      (fun _ hv => hS c (Finset.mem_union_left _ hv))
      (fun _ hv => hS c (Finset.mem_union_right _ hv)))
    R H Γ i hR hT (fun b _ => retained_models_four hC _ T b hLine)

open QuarticComparison ContentShell

include hW hA hS hred hI hf hBW D hMattuck hLine in
theorem actual_unit_signed_four_direct (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hbad : ∀ a, 0 < a → CubicPoint.cubicConductorPrecision hC hSt hP ≤ a → ∃ b ε t, WindowPowers 20 24 (Module.finrank ℚ K) a b ε t ∧
      BadEstimateFour hC (fun _ _ => 1) T D b ε a (fun c X => conductorTest quadricDeltaStarInvariantPair 24 (chosenContent c) hC a X)) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun _ _ => 1)) := by
  obtain ⟨a,ha,hc,hp,_⟩ := window_precision_four (K:=K) (CubicPoint.cubicConductorPrecision hC hSt hP)
  obtain ⟨b,ε,t,hs,hbad'⟩ := hbad a ha hc
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  have hC₀ : ∀ c, contentSupport (chosenContent c) ⊆ T c := fun c _ hv => hS c (Finset.mem_union_right _ hv)
  have hL : LowFour K := low_four_direct
  have hlocal := marked_shell_four hMattuck hExc hC₀ hL
  exact signed_raw_four hC _ T hW (fun _ _ => Or.inr rfl)
    hA hS hred hI C hf _ (unit_estimate hC hBW.basic hA hSt hP) hBW a ha D _ b ε t hs hp
    (fun c X Z _ => selected_unit_four hC c (T c) b X Z a hSt hP hc (hExc c))
    (joint_equality_unit quadricDeltaStarInvariantPair 24 hC T (fun a v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4 a
      (fun c => (hlocal c).1) ha (fun c => (hlocal c).2) (fun c => hp c (T c)) hSt hP hc hExc)
    (retained_models_ht_four hC _ T b hLine) hL (fun X Z _ => raw_shell_nonneg hC hSt X Z) hbad'

include hW hA hS hred hI hf hBW D hMattuck hLine in
theorem actual_cell_signed_four_direct (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c)
    (hbad : ∀ a, 0 < a → CubicPoint.cubicCellPrecision R H Γ i hR ≤ a → ∃ b ε t, WindowPowers 20 24 (Module.finrank ℚ K) a b ε t ∧
      BadEstimateFour hC (fun X E => ind (actualCellInside R H Γ i X E)) T D b ε a (fun c X => cellTest quadricDeltaStarInvariantPair 24 R H Γ i (chosenContent c) a X)) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun X E => ind (actualCellInside R H Γ i X E))) := by
  obtain ⟨a,ha,hc,hp,_⟩ := window_precision_four (K:=K) (CubicPoint.cubicCellPrecision R H Γ i hR)
  obtain ⟨b,ε,t,hs,hbad'⟩ := hbad a ha hc
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  have hC₀ : ∀ c, contentSupport (chosenContent c) ⊆ T c := fun c _ hv => hS c (Finset.mem_union_right _ hv)
  have hL : LowFour K := low_four_direct
  have hlocal := marked_shell_four hMattuck hExc hC₀ hL
  exact signed_raw_four hC _ T hW (fun X E => by unfold ind; split <;> simp)
    hA hS hred hI C hf _ (cell_estimate hC R H Γ i hR hBW.basic hA) hBW a ha D _ b ε t hs hp
    (fun c X Z hX => selected_cell_four hC c (T c) b X Z a R H Γ i hR hc (hT c) hX)
    (joint_equality_cell quadricDeltaStarInvariantPair 24 hC T (fun a v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4 a
      (fun c => (hlocal c).1) ha (fun c => (hlocal c).2) (fun c => hp c (T c)) R H Γ i hR hc hT)
    (retained_models_ht_four hC _ T b hLine) hL (cell_shell_nonneg hC R H Γ i hR) hbad'

include hW hA hS hred hI hf hBW D hMattuck hLine in
theorem unit_signed_four_direct (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun _ _ => 1)) := by
  refine actual_unit_signed_four_direct hC T hW hA hS hred hI C hf hBW D hMattuck hLine hSt hP ?_
  intro k _ hk
  refine bad_estimate_four hC T hW hA hS hred hI C hf hBW.basic D (low_four_direct) hSt hP k _ _ ?_
  intro c q X Z _ t ht p z hp ha hz
  exact recover_unit_four hC c (T c) k X Z p hp ha q t ht z hz hSt hP hk
    (fun _ hv => hS c (Finset.mem_union_left _ hv))

include hW hA hS hred hI hf hBW D hMattuck hLine in
theorem cell_signed_four_direct (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c) :
    UniformShellSaving (Centered.rawDifference hC 4 4 (fun X E => ind (actualCellInside R H Γ i X E))) := by
  refine actual_cell_signed_four_direct hC T hW hA hS hred hI C hf hBW D hMattuck hLine R H Γ i hR hT ?_
  intro k _ hk
  refine bad_estimate_four hC T hW hA hS hred hI C hf hBW.basic D (low_four_direct) hSt hP k _ _ ?_
  intro c q X Z hX t ht p z hp ha hz
  exact recover_cell_four hC c (T c) k X Z p hp ha q t ht z hz R H Γ i hR hk (hT c) hX

end SelmerRank.HigherRecord

namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized WeilPairAdmissible QuarticPoint HigherLocalComparison
variable {K : Type} [Field K] [NumberField K] [Fintype (QuadricWeilBeta.Class K)]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : QuadricWeilBeta.Class K, CoverFour q)
    (hMattuck : MattuckInput K)
    (hLine : StableLineInput K 4)

include hW hA hSt hP hred hI hf hBW D hMattuck hLine in
theorem unit_increment_four_direct (negative : IsoClass K → Bool) :
    IncrementComparison ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) 4 (fun _ _ => 1) := by
  apply signed_increment hC hred hI C hf negative _ 4 _ (by decide) (by decide)
    (fun _ _ => by norm_num)
  norm_num
  exact unit_signed_four_direct hC (fun c => wildPlaces K ∪ contentSupport (chosenContent c))
    hW (fixedExtension_of_supportBound hA) (fun _ => Finset.Subset.refl _) hred hI C hf hBW D
    hMattuck hLine hSt hP

include hW hA hSt hP hred hI hf hBW D hMattuck hLine in
theorem cell_increment_four_direct (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) :
    CellComparison R H (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)) 4 := by
  intro Γ i
  apply signed_increment hC hred hI C hf (rootNegative R) _ 4 _ (by decide) (by decide)
    (fun _ _ => by unfold ind; split <;> norm_num)
  norm_num
  exact cell_signed_four_direct hC (fun c => (wildPlaces K ∪ contentSupport (chosenContent c)) ∪ i.1.1)
    hW (fixedExtension_of_supportBound hA) (fun _ => Finset.subset_union_left) hred hI C hf hBW D
    hMattuck hLine hSt hP R H Γ i hR (fun _ => Finset.subset_union_right)

end SelmerRank.HigherRecord
