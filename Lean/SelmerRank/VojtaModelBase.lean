import SelmerRank.ContactFiniteness
import Mathlib.RingTheory.DedekindDomain.SInteger

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain
open scoped Classical NumberField

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph

abbrev EmptySIntegerQ := (∅ : Set (HeightOneSpectrum ℤ)).integer ℚ

def emptySIntegerQEquiv : ℤ ≃+* EmptySIntegerQ := by
  unfold EmptySIntegerQ
  rw [IsDedekindDomain.integer_empty]
  exact (Algebra.botEquivOfInjective (IsFractionRing.injective ℤ ℚ)).symm.toRingEquiv

theorem emptySIntegerQEquiv_coe (z : ℤ) : (emptySIntegerQEquiv z:ℚ) = z := by
  exact DFunLike.congr_fun (RingHom.ext_int (EmptySIntegerQ.val.toRingHom.comp emptySIntegerQEquiv.toRingHom) (Int.castRingHom ℚ)) z

def sIntegerBaseIso : fieldBase EmptySIntegerQ ≅ integerBase :=
  Scheme.Spec.mapIso emptySIntegerQEquiv.toCommRingCatIso.op

theorem sIntegerGeneric_eq :
    Spec.map (CommRingCat.ofHom EmptySIntegerQ.val.toRingHom) ≫ sIntegerBaseIso.hom = genericBase := by
  change Spec.map (CommRingCat.ofHom EmptySIntegerQ.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom emptySIntegerQEquiv.toRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext_int _ _)

variable {K : Type} [Field K] [NumberField K]
variable {W : Scheme.{0}} {π : W ⟶ rationalBase} {B : W.IdealSheafData}

def sIntegerModelBase (M : Vojta.Model π B) : M.space ⟶ fieldBase EmptySIntegerQ :=
  M.base ≫ sIntegerBaseIso.inv

theorem sIntegerModelBase_generic (M : Vojta.Model π B) :
    M.generic ≫ sIntegerModelBase M = π ≫ Spec.map (CommRingCat.ofHom EmptySIntegerQ.val.toRingHom) := by
  unfold sIntegerModelBase
  rw [← Category.assoc,M.fibre.w,Category.assoc,← sIntegerGeneric_eq,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem fieldModelHit_over_base (M : Vojta.Model π B) (P : fieldBase K ⟶ W) (v : FinitePrime K) :
    fieldModelHit M P v ↔ ∃ s : fieldBase (PrimeValuationRing v) ⟶ M.space,
      localGraphGeneric v ≫ s = P ≫ M.generic ∧
      s ≫ sIntegerModelBase M = Spec.map (CommRingCat.ofHom
        ((Int.castRingHom (PrimeValuationRing v)).comp emptySIntegerQEquiv.symm.toRingHom)) ∧
      s (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈ closure (M.generic '' Set.range B.subschemeι) := by
  refine ⟨?_,?_⟩
  · rintro ⟨s,hs,hm⟩
    refine ⟨s,hs,?_,hm⟩
    have hb : s ≫ M.base = Spec.map (CommRingCat.ofHom (Int.castRingHom (PrimeValuationRing v))) := by
      apply Spec.preimage_injective
      exact CommRingCat.hom_ext (RingHom.ext_int _ _)
    unfold sIntegerModelBase
    rw [← Category.assoc,hb]
    change Spec.map (CommRingCat.ofHom (Int.castRingHom (PrimeValuationRing v))) ≫
      Spec.map (CommRingCat.ofHom emptySIntegerQEquiv.symm.toRingHom) = _
    rw [← Spec.map_comp]
    rfl
  · rintro ⟨s,hs,_,hm⟩
    exact ⟨s,hs,hm⟩

end SelmerRank
