import SelmerRank.LocalTwoH1
import SelmerRank.CompletionPlaceExistence

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open WeierstrassCurve NumberField Polynomial
open scoped Classical NumberField.LiesOver

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Over a finite completion of a number field, the actual continuous
H¹(F,E[2]) is finite. The splitting extension is a completion of the
global splitting field, so its square-class group is finite as well. -/
theorem finiteLocalTwoH1 (W : WeierstrassCurve K) (v : FinitePrime K) :
    Finite (TorsionH1 (W⁄(LocalField v)) 2) := by
  let f := W.twoTorsionPolynomial.toPoly
  let L := f.SplittingField
  let : NumberField L := NumberField.of_module_finite K L
  obtain ⟨w,hw⟩ := exists_finitePrime_above (L:=L) v
  let : w.asIdeal.LiesOver v.asIdeal := hw
  let F := LocalField v
  let E := LocalField w
  let : Algebra F E := finiteCompletionAlgebra v w
  let : IsScalarTower K F E := finiteCompletionTower v w
  let : FiniteDimensional F E := finiteCompletionFinite v w
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Finite (SquareClasses E) := localSquareClasses_finite w
  have hsplit : ((W⁄F).twoTorsionPolynomial.toPoly.map (algebraMap F E)).Splits := by
    rw [twoTorsionPolynomial_baseChange,Polynomial.map_map,← IsScalarTower.algebraMap_eq]
    change (f.map (algebraMap K E)).Splits
    rw [IsScalarTower.algebraMap_eq K L E,← Polynomial.map_map]
    exact (SplittingField.splits f).map _
  exact twoH1_finite_of_splittingExtension (E:=E) (W⁄F) hsplit

/-- The quotient of actual local points by doubling is finite. -/
theorem finiteLocalDivisionQuotient (W : WeierstrassCurve K) [W.IsElliptic] (v : FinitePrime K) :
    Finite (DivisionQuotient (W⁄(LocalField v)).toAffine.Point 2) := by
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let V := W⁄F
  let : V.IsElliptic := by
    change (W.map (algebraMap K F)).IsElliptic
    infer_instance
  let : Finite (TorsionH1 V 2) := finiteLocalTwoH1 W v
  exact Finite.of_injective _ (kummerQuotient_injective V (divisionPoint_two V))

/-- The quadratic norm quotient is a quotient of E(F)/2E(F). -/
theorem quadraticNormQuotient_finite_of_divisionQuotient
    {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ r : F, r^2 ≠ (d:F))
    (W : WeierstrassCurve F) [Finite (DivisionQuotient W.toAffine.Point 2)] :
    Finite (quadraticNormQuotient d h W) := by
  let q : W.toAffine.Point →+ quadraticNormQuotient d h W := QuotientAddGroup.mk' _
  have hker : (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range ≤ q.ker := by
    rintro _ ⟨P,rfl⟩
    change q (2 • P)=0
    rw [map_nsmul]
    exact quadraticNormQuotient_two_kills d h W _
  let g := QuotientAddGroup.lift _ q hker
  apply Finite.of_surjective g
  intro x
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact ⟨QuotientAddGroup.mk' _ P,rfl⟩

/-- In particular, the norm dimension used in the finite-place Kramer
formula is the dimension of a finite actual quotient. -/
theorem finiteLocalNormQuotient (A : IsoClass K) (v : FinitePrime K) (d : Kˣ) :
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ h : ∀ r : LocalField v, r^2≠(finiteUnitsMap v d:LocalField v),
      Finite (quadraticNormQuotient (finiteUnitsMap v d) h (localClassCurve v A)) := by
  intro h
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let : Finite (DivisionQuotient (localClassCurve v A).toAffine.Point 2) :=
    finiteLocalDivisionQuotient (shortCurve A.out) v
  exact quadraticNormQuotient_finite_of_divisionQuotient (finiteUnitsMap v d) h _

end SelmerRank
