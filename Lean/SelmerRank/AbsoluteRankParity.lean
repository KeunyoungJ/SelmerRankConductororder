import SelmerRank.DivisionField
import SelmerRank.ShaCorankFactors
import SelmerRank.CorankArithmetic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

/-- Finiteness of point-cohomological Sha. For the rank bound with Sha finiteness, `point_sha_finiteness_of_sav`
supplies this input by comparison with the localization kernel of `SAV.main`. -/
def PointShaFinitenessInput : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L), W.IsElliptic → Finite (PointSha W)

variable {K : Type} [Field K] [NumberField K]

def ShaPrimaryOnTwoDivisionField (hG : GeometricMultiplicationInput K) (E : IsoClass K) : Prop :=
  let W := shortCurve E.out
  letI : Finite (GeometricTorsion W 2) := (hG E 2 (by decide)).2.1
  let L := torsionField W 2
  letI : FiniteDimensional K L := (torsionField_finite W 2).1
  letI : NumberField L := NumberField.of_module_finite K L
  Finite (primarySubgroup (PointSha (W⁄L)) 2) ∧ Finite (primarySubgroup (PointSha (W⁄L)) 3)

theorem shaPrimaryOnTwoDivisionField_of_finiteness (hG : GeometricMultiplicationInput K)
    (hSha : PointShaFinitenessInput) (E : IsoClass K) : ShaPrimaryOnTwoDivisionField hG E := by
  dsimp [ShaPrimaryOnTwoDivisionField]
  let W := shortCurve E.out
  let : Finite (GeometricTorsion W 2) := (hG E 2 (by decide)).2.1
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
def DokchitserAbsoluteParityInput {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hG : GeometricMultiplicationInput K) : Prop :=
  ∀ E, ShaPrimaryOnTwoDivisionField hG E → (-1:ℝ)^(classRank K E) = rootSign (rootNegative R E)

theorem rankParity_of_sha_finiteness {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hG : GeometricMultiplicationInput K) (hSha : PointShaFinitenessInput)
    (hpar : DokchitserAbsoluteParityInput R hG) :
    ∀ E, rootNegative R E = decide (classRank K E % 2 = 1) :=
  fun E => absParity_of_rootSign _ _ (hpar E (shaPrimaryOnTwoDivisionField_of_finiteness hG hSha E))

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT hMW in
theorem actualRankGoal_of_sha_finiteness
    (hs : IncrementComparison F₀ h₀ 5 (fun _ _ => 1))
    (hc : CellComparison R H h₀ 5)
    (hSha : PointShaFinitenessInput) (hpar : DokchitserAbsoluteParityInput R hG) :
    RankGoal F₀ :=
  actualRankGoal_of_shells R H hBW hA hR hP hred hI hG C hf hGood hKT hMW hs hc
    (rankParity_of_sha_finiteness R hG hSha hpar)

end SelmerRank
