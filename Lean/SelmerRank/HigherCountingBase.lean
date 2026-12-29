import SelmerRank.VojtaModelBase

/-! The empty counting set for the rational number field has base
ring the integers. Transport both the generic map and the pullback
condition along the base isomorphism. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph

abbrev RationalCountingRing := (∅ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ

def rationalCountingEquiv : ℤ ≃+* RationalCountingRing := by
  unfold RationalCountingRing
  rw [IsDedekindDomain.integer_empty]
  exact Rat.ringOfIntegersEquiv.symm.trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ)).symm.toRingEquiv

def rationalCountingIso : fieldBase RationalCountingRing ≅ integerBase :=
  Scheme.Spec.mapIso rationalCountingEquiv.toCommRingCatIso.op

theorem rational_counting_generic :
    Spec.map (CommRingCat.ofHom RationalCountingRing.val.toRingHom) ≫
      rationalCountingIso.hom = genericBase := by
  change Spec.map (CommRingCat.ofHom RationalCountingRing.val.toRingHom) ≫
    Spec.map (CommRingCat.ofHom rationalCountingEquiv.toRingHom) = _
  rw [←Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext_int _ _)

theorem rational_counting_fibre {W : Scheme.{0}} {π : W ⟶ rationalBase}
    {B : W.IdealSheafData} (M : Vojta.Model π B) :
    IsPullback M.generic π (M.base ≫ rationalCountingIso.inv)
      (Spec.map (CommRingCat.ofHom RationalCountingRing.val.toRingHom)) := by
  apply M.fibre.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) rationalCountingIso
  · simp
  · simp
  · simp
  · simpa using rational_counting_generic.symm

end SelmerRank.HigherRecord
