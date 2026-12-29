import SelmerRank.ActualMultiplicationRankCells
import SelmerRank.ActualMordellWeilMultiplication
import SelmerRank.TorsionFreeAbsoluteRank

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField Topology

namespace SelmerRank

section AbsoluteParity
variable {K : Type} [Field K] [NumberField K]
def ShaPrimaryOnTwoDivisionField_actualMultiplication (E : IsoClass K) : Prop :=
  let W := shortCurve E.out
  letI : Finite (GeometricTorsion W 2) := (actualGeometricMultiplication_small E 2 (by decide) (by decide)).2.1
  let L := torsionField W 2
  letI : FiniteDimensional K L := (torsionField_finite W 2).1
  letI : NumberField L := NumberField.of_module_finite K L
  Finite (primarySubgroup (PointSha (W⁄L)) 2) ∧ Finite (primarySubgroup (PointSha (W⁄L)) 3)

theorem shaPrimaryOnTwoDivisionField_of_finiteness_actualMultiplication (hSha : PointShaFinitenessInput) (E : IsoClass K) : ShaPrimaryOnTwoDivisionField_actualMultiplication E := by
  dsimp [ShaPrimaryOnTwoDivisionField_actualMultiplication]
  let W := shortCurve E.out
  let : Finite (GeometricTorsion W 2) := (actualGeometricMultiplication_small E 2 (by decide) (by decide)).2.1
  let L := torsionField W 2
  let : FiniteDimensional K L := (torsionField_finite W 2).1
  let : NumberField L := NumberField.of_module_finite K L
  let : (W⁄L).IsElliptic := by
    change (W.map (algebraMap K L)).IsElliptic
    infer_instance
  let : Finite (PointSha (W⁄L)) := hSha L (W⁄L) inferInstance
  change Finite (primarySubgroup (PointSha (W⁄L)) 2) ∧ Finite (primarySubgroup (PointSha (W⁄L)) 3)
  exact ⟨Finite.of_injective Subtype.val Subtype.val_injective,Finite.of_injective Subtype.val Subtype.val_injective⟩

/-- Dokchitser-Dokchitser Theorem 1.2. The two-division field is the
minimal embedded field of definition of the geometric 2-torsion. -/
def DokchitserAbsoluteParityInput_actualMultiplication {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    : Prop :=
  ∀ E, ShaPrimaryOnTwoDivisionField_actualMultiplication E → (-1:ℝ)^(classRank K E) = rootSign (rootNegative R E)

theorem rankParity_of_sha_finiteness_actualMultiplication {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    ∀ E, rootNegative R E = decide (classRank K E % 2 = 1) :=
  fun E => absParity_of_rootSign _ _ (hpar E (shaPrimaryOnTwoDivisionField_of_finiteness_actualMultiplication hSha E))

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT hMW in
theorem actualRankGoal_of_sha_finiteness_actualMultiplication
    (hs : IncrementComparison F₀ h₀ 5 (fun _ _ => 1))
    (hc : CellComparison R H h₀ 5)
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal F₀ :=
  actualRankGoal_of_shells_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT hMW hs hc
    (rankParity_of_sha_finiteness_actualMultiplication R hSha hpar)
end AbsoluteParity

section CommonShellRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT hMW in
theorem actualRankGoal_of_common_shells_actualMultiplication
    (r : ℝ)
    (hs : CommonShellCount F₀ h₀ 5 r (fun _ _ => 1))
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal F₀ := by
  let hS := localRootStability_conductor R hR
  have he := hs.calibrate_actualMultiplication hBW hA hC hS hP hred hI C hf (rootNegative R) (by decide) (by decide) ht
  have hcell := cellComparison_of_common_shells hC R H h₀ he hc
  rw [he] at hs
  exact actualRankGoal_of_sha_finiteness_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT hMW
    (hs.saving hC (rootNegative R) h₀ (fun _ _ => by norm_num)) hcell hSha hpar
end CommonShellRank

section UnitRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankGoal_of_unit_orbits_actualMultiplication
    (r : ℝ)
    (ho : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r)
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal F₀ := by
  have hMW := actualMordellWeil_withoutGeometricInput hC hred hI C hf
  have hS := localRootStability_conductor R hR
  have hs := ho.to_common_actualMultiplication hC (rootNegative R) hBW hA hS hP hred hI C hf (by decide) (by decide)
  exact actualRankGoal_of_common_shells_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT hMW
    r hs ht hc hSha hpar
end UnitRank

section CellRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankGoal_of_cell_orbits_actualMultiplication
    (r : ℝ)
    (ho : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r)
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r)
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal F₀ := by
  exact actualRankGoal_of_unit_orbits_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT
    r ho ht (fun Γ i => (hc Γ i).to_common_actualMultiplication R H Γ i hBW hA hR hred hI C hf h₀ (by decide) (by decide)) hSha hpar
end CellRank

section TorsionFreeRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankGoal_of_torsionFree_orbits_actualMultiplication
    (r : ℝ)
    (ho : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 5 r)
    (ht : HeightIncrementLimit F₀ h₀ 5)
    (hc : ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 5 r)
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput_actualMultiplication R) :
    RankGoal F₀ :=
  actualRankGoal_of_cell_orbits_actualMultiplication R H hBW (fixedExtension_of_supportBound hA)
    hR hP hred hI C hf hGood hKT r
    (ho.to_unit_actualMultiplication hC (rootNegative R) hred hI C hf h₀ (by decide) (by decide)) ht
    (fun Γ i => (hc Γ i).to_cell_actualMultiplication hred hI C hf R H Γ i h₀ (by decide) (by decide))
    hSha hpar
end TorsionFreeRank

end SelmerRank
