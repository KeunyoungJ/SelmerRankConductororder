import SelmerRank.ActualSmallSelmerBounds
import SelmerRank.SelmerDescent

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem classPoints_fg_actualMultiplication (E : IsoClass K)
    (hfin : Finite (SelmerClasses (shortCurve E.out) 2)) : AddGroup.FG (ClassPoints K E) := by
  let W := shortCurve E.out
  have hd := actualDivisionPoint_small E 2 (by decide) (by decide)
  let : Finite (DivisionQuotient W.toAffine.Point 2) :=
    Finite.of_injective (kummerToSelmer W hd) (kummerToSelmer_injective W hd)
  have hi : (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨B,hB⟩ := Affine.approx_parallelogram_law W.toAffine
  exact AddCommGroup.fg_of_descent' (h:=Affine.Point.naiveHeight (W:=W.toAffine))
    hi (fun P=>Height.logHeight_nonneg P.xRep) hB

theorem mordellWeil_actualMultiplication_of_two_selmer
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2)) : MordellWeilInput K := by
  intro W hW
  let T : EllipticEquation K := ⟨W,hW⟩
  obtain ⟨E,hE⟩ := equationClassOf_bijective.surjective (Quotient.mk _ T)
  have he : (Quotient.mk (equationSetoid K) ⟨shortCurve E.out,inferInstance⟩)=
      Quotient.mk (equationSetoid K) T := by
    change equationClassOf (Quotient.mk (scale K 2) E.out)=_
    rw [Quotient.out_eq,hE]
  obtain ⟨C,hC⟩ := Quotient.exact he
  change C•shortCurve E.out=W at hC
  subst W
  let : AddGroup.FG (shortCurve E.out).toAffine.Point := classPoints_fg_actualMultiplication E (hfin E)
  let e := (Affine.Point.equivVariableChange (shortCurve E.out) C).symm
  exact AddGroup.fg_of_surjective (f:=e.toAddMonoidHom) e.surjective

theorem actualMordellWeil_withoutGeometricInput (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) : MordellWeilInput K := by
  apply mordellWeil_actualMultiplication_of_two_selmer
  exact (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (fun _=>false)
    C hf (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1 2 (by decide) (by decide)

end SelmerRank
