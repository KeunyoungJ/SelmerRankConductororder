import SelmerRank.HigherCountingBase
import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant

/-! The empty finite exclusion set of the closed-point bound, over ℚ.
Both contact tests use the closure of the generic support, even for
models whose chosen integral divisor has vertical components. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith

variable {W : Scheme.{0}} {π : W ⟶ rationalBase} {B : W.IdealSheafData}
    {E : Type} [Field E] [NumberField E]

def emptyCountingEquiv : ℤ ≃+* countingBase (∅ : Finset (FinPlace ℚ)) := by
  unfold countingBase
  rw [Finset.coe_empty]
  exact rationalCountingEquiv

def emptyCountingIso : Sp (countingBase (∅ : Finset (FinPlace ℚ))) ≅ integerBase :=
  Scheme.Spec.mapIso emptyCountingEquiv.toCommRingCatIso.op

def reductionModel (M : Vojta.Model π B) : ReductionModel (K := ℚ) π where
  S := ∅
  Y := M.space
  model := M.base ≫ emptyCountingIso.inv
  proper := by
    let : IsProper M.base := M.proper
    infer_instance
  j := M.generic
  pb := by
    apply M.fibre.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) emptyCountingIso
    · simp
    · simp
    · simp
    · simp only [Iso.refl_hom, Category.id_comp]
      symm
      change Spec.map (CommRingCat.ofHom (countingBase (∅ : Finset (FinPlace ℚ))).val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom emptyCountingEquiv.toRingHom) = _
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext_int _ _)

theorem reduction_contact (M : Vojta.Model π B) (P : fieldBase E ⟶ W) (v : FinitePrime E) :
    (reductionModel M).contact (Set.range B.subschemeι) ⟨P⟩ v ↔ fieldModelHit M P v := by
  constructor
  · rintro ⟨_, y, hy, hz⟩
    exact ⟨y.hom, congrArg Scheme.pt.hom hy, hz⟩
  · rintro ⟨s, hs, hz⟩
    refine ⟨Finset.notMem_empty _, ⟨s⟩, ?_, hz⟩
    exact Scheme.pt.ext hs

theorem reduction_count (M : Vojta.Model π B) (P : fieldBase E ⟶ W) :
    (reductionModel M).count (Set.range B.subschemeι) ⟨P⟩ =
      fieldModelCount M P / Module.finrank ℚ E := by
  unfold ReductionModel.count fieldModelCount
  congr 1
  apply finsum_congr
  intro v
  rw [if_congr (reduction_contact M P v) rfl rfl]
  rfl

end SelmerRank.HigherRecord
