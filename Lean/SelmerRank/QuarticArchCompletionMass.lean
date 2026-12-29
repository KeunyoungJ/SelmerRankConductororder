import SelmerRank.QuarticArchKummerMass
import SelmerRank.QuarticArchAction
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open WeierstrassCurve Matrix NumberField
open scoped Classical MatrixGroups BigOperators ENNReal NumberField

namespace SelmerRank.QuarticPoint

section BaseChange
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    (W : WeierstrassCurve F) (hs : Function.Surjective (algebraMap F M))

include hs in
theorem point_baseChange_surjective :
    Function.Surjective (Affine.Point.baseChange (W' := W) F M) := by
  intro P
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    obtain ⟨u,hu⟩ := hs x
    obtain ⟨v,hv⟩ := hs y
    have hn : W.toAffine.Nonsingular u v := by
      apply (W.toAffine.baseChange_nonsingular (Algebra.ofId F M).injective u v).mp
      change (W⁄M).toAffine.Nonsingular (algebraMap F M u) (algebraMap F M v)
      rwa [hu,hv]
    refine ⟨Affine.Point.some u v hn,?_⟩
    exact Affine.Point.some.injEq .. |>.mpr ⟨hu,hv⟩

def pointBaseEquiv : W.toAffine.Point ≃+ (W⁄M).toAffine.Point :=
  AddEquiv.ofBijective (Affine.Point.baseChange (W' := W) F M)
    ⟨Affine.Point.map_injective _,point_baseChange_surjective W hs⟩

include hs in
theorem division_card_baseChange :
    Nat.card (DivisionQuotient W.toAffine.Point 2) =
      Nat.card (DivisionQuotient (W⁄M).toAffine.Point 2) := by
  rw [←AddSubgroup.index_eq_card,←AddSubgroup.index_eq_card,
    ←AddSubgroup.index_map_equiv _ (pointBaseEquiv W hs),AddEquiv.map_range_nsmulAddMonoidHom]

include hs in
theorem torsion_card_baseChange :
    Nat.card (Torsion W) = Nat.card (Torsion (W⁄M)) := by
  let e := pointBaseEquiv W hs
  refine Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro P
  change (2 • P = 0) ↔ 2 • e P = 0
  rw [←map_nsmul,map_eq_zero_iff _ e.injective]

variable [CharZero F] [CharZero M] [W.IsShortNF] [W.IsElliptic]

include hs in
theorem solubleOrbit_mass_baseChange (c : ℝ)
    (hm : Finite (SolubleOrbit (W⁄M)) ∧
      (∑ᶠ o : SolubleOrbit (W⁄M),
        (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,M))ᵐᵒᵖ o.out.val.val)) = c) :
    Finite (SolubleOrbit W) ∧
      (∑ᶠ o : SolubleOrbit W,
        (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ o.out.val.val)) = c := by
  obtain ⟨hfin,he⟩ := hm
  let : Finite (DivisionQuotient (W⁄M).toAffine.Point 2) :=
    Finite.of_equiv _ (solubleOrbitEquiv (W⁄M))
  let : Finite (DivisionQuotient W.toAffine.Point 2) :=
    Nat.finite_of_card_ne_zero ((division_card_baseChange W hs).trans_ne Nat.card_pos.ne')
  refine ⟨Finite.of_equiv _ (solubleOrbitEquiv W).symm,?_⟩
  rw [solubleOrbit_mass,division_card_baseChange W hs,torsion_card_baseChange W hs,
    ←solubleOrbit_mass]
  exact he

end BaseChange

variable {K : Type} [Field K] [NumberField K] (v : InfinitePlace K)
local instance archMassCharZero : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

theorem solubleOrbit_mass_infinitePlace (W : WeierstrassCurve v.Completion)
    [W.IsShortNF] [W.IsElliptic] :
    Finite (SolubleOrbit W) ∧
      (∑ᶠ o : SolubleOrbit W,
        (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,v.Completion))ᵐᵒᵖ o.out.val.val)) =
      1/2^v.mult := by
  rcases v.isReal_or_isComplex with hr|hc
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
    let : Algebra v.Completion ℝ := e.toRingHom.toAlgebra
    rw [hr.mult_eq_one,pow_one]
    exact solubleOrbit_mass_baseChange (M:=ℝ) W e.surjective _ (solubleOrbit_mass_real (W⁄ℝ))
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let : Algebra v.Completion ℂ := e.toRingHom.toAlgebra
    rw [hc.mult_eq_two,show (2:ℝ)^2=4 by norm_num]
    exact solubleOrbit_mass_baseChange (M:=ℂ) W e.surjective _ (solubleOrbit_mass_complex (W⁄ℂ))

theorem solubleOrbit_mass_infinitePlace_ennreal (W : WeierstrassCurve v.Completion)
    [W.IsShortNF] [W.IsElliptic] :
    (∑' o : SolubleOrbit W,
      (Nat.card (MulAction.stabilizer (PGL(Fin 2,v.Completion))ᵐᵒᵖ o.out.val.val):ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (1/2^v.mult) := by
  obtain ⟨hfin,he⟩ := solubleOrbit_mass_infinitePlace v W
  rw [solubleOrbit_mass_ennreal,he]

end SelmerRank.QuarticPoint
