import SelmerRank.IncrementMean
import SelmerRank.CoordinateChange
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

/-! Weak Mordell–Weil from the existing Selmer finiteness argument.
Only the height and descent API of the pinned Mathlib is needed here. -/

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem classPoints_fg_of_two_selmer (hG : GeometricMultiplicationInput K)
    (E : IsoClass K) (hfin : Finite (SelmerClasses (shortCurve E.out) 2)) :
    AddGroup.FG (ClassPoints K E) := by
  let W := shortCurve E.out
  have hd := divisionPoint_of_geometric_multiplication hG E (m:=2) (by decide)
  let : Finite (DivisionQuotient W.toAffine.Point 2) :=
    Finite.of_injective (kummerToSelmer W hd) (kummerToSelmer_injective W hd)
  have hi : (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨B,hB⟩ := Affine.approx_parallelogram_law W.toAffine
  exact AddCommGroup.fg_of_descent' (h:=Affine.Point.naiveHeight (W:=W.toAffine))
    hi (fun P => Height.logHeight_nonneg P.xRep) hB

theorem mordellWeil_of_two_selmer (hG : GeometricMultiplicationInput K)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2)) :
    MordellWeilInput K := by
  intro W hW
  let T : EllipticEquation K := ⟨W,hW⟩
  obtain ⟨E,hE⟩ := equationClassOf_bijective.surjective (Quotient.mk _ T)
  have he : (Quotient.mk (equationSetoid K) ⟨shortCurve E.out,inferInstance⟩) =
      Quotient.mk (equationSetoid K) T := by
    change equationClassOf (Quotient.mk (scale K 2) E.out) = _
    rw [Quotient.out_eq,hE]
  obtain ⟨C,hC⟩ := Quotient.exact he
  change C • shortCurve E.out = W at hC
  subst W
  let : AddGroup.FG (shortCurve E.out).toAffine.Point := classPoints_fg_of_two_selmer hG E (hfin E)
  let e := (Affine.Point.equivVariableChange (shortCurve E.out) C).symm
  exact AddGroup.fg_of_surjective (f:=e.toAddMonoidHom) e.surjective

theorem actualMordellWeil (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) : MordellWeilInput K := by
  apply mordellWeil_of_two_selmer hG
  exact (uniform_selmer_bounds_of_local_inertia (actualConductorData hC) (fun _ => false)
    C hf hG (actualDivisionFiberCondition hC hred)
    (localInertiaCriterion_of_restriction hI)).1 2 (by decide) (by decide)

end SelmerRank
