import SelmerRank.ArchLocalKummer
import Mathlib.FieldTheory.Finiteness

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (W : WeierstrassCurve F)

theorem extensionNormQuotient_finite (hdeg : Module.finrank F E ∣ 2)
    [Finite (DivisionQuotient W.toAffine.Point 2)] :
    Finite (extensionNormQuotient (E:=E) W) := by
  let q : W.toAffine.Point →+ extensionNormQuotient (E:=E) W := QuotientAddGroup.mk' _
  have hker : (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range ≤ q.ker := by
    rintro _ ⟨P,rfl⟩
    change q (2 • P)=0
    rw [map_nsmul]
    exact extensionNormQuotient_two_kills W hdeg _
  let g := QuotientAddGroup.lift _ q hker
  apply Finite.of_surjective g
  intro x
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact ⟨QuotientAddGroup.mk' _ P,rfl⟩

/-- The actual quotient index is a power of two with exponent the
dimension used in the parity formula. Its finiteness is explicit. -/
theorem extensionNormQuotient_card (hdeg : Module.finrank F E ∣ 2)
    [Finite (DivisionQuotient W.toAffine.Point 2)] :
    Nat.card (extensionNormQuotient (E:=E) W) = 2^(extensionNormDimension W hdeg) := by
  let : Finite (extensionNormQuotient (E:=E) W) := extensionNormQuotient_finite W hdeg
  let : Module (ZMod 2) (extensionNormQuotient (E:=E) W) :=
    AddCommGroup.zmodModule (extensionNormQuotient_two_kills W hdeg)
  let : Module.Finite (ZMod 2) (extensionNormQuotient (E:=E) W) :=
    Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_zmod]
  rfl

variable {K : Type} [Field K] [NumberField K]

theorem finiteLocalNormIndex_card (A : IsoClass K) (v : FinitePrime K) (d : Kˣ) :
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ h : ∀ r : LocalField v, r^2≠(finiteUnitsMap v d:LocalField v),
      Nat.card (quadraticNormQuotient (finiteUnitsMap v d) h (localClassCurve v A)) =
        2^(finiteTwistNormIndex A d v) := by
  intro h
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Finite (DivisionQuotient (localClassCurve v A).toAffine.Point 2) :=
    finiteLocalDivisionQuotient (shortCurve A.out) v
  have hdeg : Module.finrank F (QuadraticField (finiteUnitsMap v d) h) ∣ 2 := by
    rw [quadraticField_finrank]
  have he := extensionNormQuotient_card (localClassCurve v A) hdeg
  rw [finiteTwistNormIndex,localNormIndex,dite_eq_left h]
  exact he

theorem archLocalNormIndex_card (A : IsoClass K) (v : NumberField.InfinitePlace K) (d : Kˣ) :
    letI : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ h : ∀ r : v.Completion, r^2≠(archUnitsMap v d:v.Completion),
      Nat.card (quadraticNormQuotient (archUnitsMap v d) h ((shortCurve A.out)⁄v.Completion)) =
        2^(archTwistNormIndex A d v) := by
  intro h
  let F := v.Completion
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Finite (DivisionQuotient ((shortCurve A.out)⁄F).toAffine.Point 2) :=
    archLocalDivisionQuotient_finite (shortCurve A.out) v
  have hdeg : Module.finrank F (QuadraticField (archUnitsMap v d) h) ∣ 2 := by
    rw [quadraticField_finrank]
  have he := extensionNormQuotient_card ((shortCurve A.out)⁄F) hdeg
  rw [archTwistNormIndex,localNormIndex,dite_eq_left h]
  exact he

end SelmerRank
