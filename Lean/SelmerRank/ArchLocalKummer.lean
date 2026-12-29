import SelmerRank.ArchSquareClasses
import Mathlib.FieldTheory.PrimitiveElement

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open WeierstrassCurve NumberField Polynomial
open scoped Classical NumberField.LiesOver

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem archLocalTwoH1_finite (W : WeierstrassCurve K) (v : InfinitePlace K) :
    Finite (TorsionH1 (W⁄v.Completion) 2) := by
  let f := W.twoTorsionPolynomial.toPoly
  let L := f.SplittingField
  let : NumberField L := NumberField.of_module_finite K L
  obtain ⟨w,hw⟩ := exists_infinitePlace_above (L:=L) v
  let : w.LiesOver v := hw
  let F := v.Completion
  let E := w.Completion
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨r,hr⟩ := Field.exists_primitive_element K L
  have hr' : Algebra.adjoin K ({r}:Set L) = ⊤ :=
    Algebra.adjoin_eq_top_of_intermediateField (fun x _ => Algebra.IsAlgebraic.isAlgebraic x) hr
  let : FiniteDimensional F E := infiniteCompletionFinite_of_primitive v w r hr'
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Finite (SquareClasses E) := archSquareClasses_finite w
  have hsplit : ((W⁄F).twoTorsionPolynomial.toPoly.map (algebraMap F E)).Splits := by
    rw [twoTorsionPolynomial_baseChange,Polynomial.map_map,← IsScalarTower.algebraMap_eq]
    change (f.map (algebraMap K E)).Splits
    rw [IsScalarTower.algebraMap_eq K L E,← Polynomial.map_map]
    exact (SplittingField.splits f).map _
  exact twoH1_finite_of_splittingExtension (E:=E) (W⁄F) hsplit

theorem archLocalDivisionQuotient_finite (W : WeierstrassCurve K) [W.IsElliptic]
    (v : InfinitePlace K) : Finite (DivisionQuotient (W⁄v.Completion).toAffine.Point 2) := by
  let F := v.Completion
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let V := W⁄F
  let : V.IsElliptic := by
    change (W.map (algebraMap K F)).IsElliptic
    infer_instance
  let : Finite (TorsionH1 V 2) := archLocalTwoH1_finite W v
  exact Finite.of_injective _ (kummerQuotient_injective V (divisionPoint_two V))

theorem archLocalNormQuotient_finite (A : IsoClass K) (v : InfinitePlace K) (d : Kˣ) :
    letI : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ h : ∀ r : v.Completion, r^2≠(archUnitsMap v d:v.Completion),
      Finite (quadraticNormQuotient (archUnitsMap v d) h ((shortCurve A.out)⁄v.Completion)) := by
  intro h
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  let : Finite (DivisionQuotient ((shortCurve A.out)⁄v.Completion).toAffine.Point 2) :=
    archLocalDivisionQuotient_finite (shortCurve A.out) v
  exact quadraticNormQuotient_finite_of_divisionQuotient (archUnitsMap v d) h _

end SelmerRank
