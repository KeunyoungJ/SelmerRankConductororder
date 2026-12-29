import Conductor.CartierAtlas
import Mathlib.AlgebraicGeometry.FunctionField

/-! Evaluate the function field at the common generic point of the
Cartier atlas. The fraction condition on each chart gives surjectivity. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph

variable {W : Scheme.{0}} [IsIntegral W] {F : Type} [Field F] {I : Type} {n : ℕ}
    (A : CartierAtlas W F I n)

def atlasGeneric (i : I) : Spec (CommRingCat.of F) ⟶ W := A.generic i ≫ A.incl i

theorem atlas_generic_point (i : I) :
    atlasGeneric A i (genericPoint (Spec (CommRingCat.of F))) = genericPoint W := by
  have : IsOpenImmersion (A.incl i) := A.immersion i
  have : IsDomain (A.RingAt i) := Function.Injective.isDomain _ (A.injective i)
  rw [atlasGeneric,Scheme.Hom.comp_apply,←genericPoint_eq_of_isOpenImmersion (A.incl i)]
  congr 1
  rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  exact (RingHom.injective_iff_ker_eq_bot _).mp (A.injective i)

def genericPointEval (q : Spec (CommRingCat.of F) ⟶ W)
    (hq : q (genericPoint (Spec (CommRingCat.of F))) = genericPoint W) : W.functionField →+* F :=
  let p := genericPoint (Spec (CommRingCat.of F))
  let t := W.presheaf.stalkCongr (Inseparable.of_eq hq.symm)
  let g := q.stalkMap p
  letI : Algebra F (Spec (CommRingCat.of F)).functionField :=
    (StructureSheaf.toStalk (CommRingCat.of F) p).hom.toAlgebra
  letI : IsFractionRing F (Spec (CommRingCat.of F)).functionField :=
    functionField_isFractionRing_of_affine (CommRingCat.of F)
  let e := IsFractionRing.algEquiv F F (Spec (CommRingCat.of F)).functionField
  e.symm.toRingHom.comp (g.hom.comp t.hom.hom)


def atlasGenericEval (i : I) : W.functionField →+* F :=
  genericPointEval (atlasGeneric A i) (atlas_generic_point A i)

def atlasChartValue (i : I) (x : A.RingAt i) : W.functionField :=
  let p := genericPoint (Spec (CommRingCat.of F))
  let t := W.presheaf.stalkCongr (Inseparable.of_eq (atlas_generic_point A i).symm)
  let f := A.incl i
  let g := A.generic i
  letI : IsOpenImmersion f := A.immersion i
  let r := StructureSheaf.toStalk (CommRingCat.of (A.RingAt i)) (g p)
  t.inv (inv (f.stalkMap (g p)) (r x))

theorem atlas_generic_eval_chart (i : I) (x : A.RingAt i) :
    atlasGenericEval A i (atlasChartValue A i x) = A.ρ i x := by
  let p := genericPoint (Spec (CommRingCat.of F))
  let t := W.presheaf.stalkCongr (Inseparable.of_eq (atlas_generic_point A i).symm)
  let f := A.incl i
  let g := A.generic i
  have : IsOpenImmersion f := A.immersion i
  let r := StructureSheaf.toStalk (CommRingCat.of (A.RingAt i)) (g p)
  let z := t.inv (inv (f.stalkMap (g p)) (r x))
  let : Algebra F (Spec (CommRingCat.of F)).functionField :=
    (StructureSheaf.toStalk (CommRingCat.of F) p).hom.toAlgebra
  let : IsFractionRing F (Spec (CommRingCat.of F)).functionField :=
    functionField_isFractionRing_of_affine (CommRingCat.of F)
  let e := IsFractionRing.algEquiv F F (Spec (CommRingCat.of F)).functionField
  change e.symm ((g ≫ f).stalkMap p (t.hom z)) = _
  rw [Scheme.Hom.stalkMap_comp]
  change e.symm (g.stalkMap p (f.stalkMap (g p) (t.hom z))) = _
  rw [show t.hom z = inv (f.stalkMap (g p)) (r x) from Iso.inv_hom_id_apply t _,
    show f.stalkMap (g p) (inv (f.stalkMap (g p)) (r x)) = r x from
      Iso.inv_hom_id_apply (asIso (f.stalkMap (g p))) _]
  apply e.symm_apply_eq.mpr
  exact stalkMap_toStalk_apply (CommRingCat.ofHom (A.ρ i)) p x

theorem atlas_generic_surjective (i : I) : Function.Surjective (atlasGenericEval A i) := by
  intro y
  obtain ⟨a,b,_,rfl⟩ := A.fractions i y
  exact ⟨atlasChartValue A i a / atlasChartValue A i b,by rw [map_div₀,atlas_generic_eval_chart,atlas_generic_eval_chart]⟩

def atlasFunctionField (i : I) : W.functionField ≃+* F :=
  RingEquiv.ofBijective (atlasGenericEval A i)
    ⟨(atlasGenericEval A i).injective,atlas_generic_surjective A i⟩


theorem generic_eval_congr (q r : Spec (CommRingCat.of F) ⟶ W)
    (hq : q (genericPoint (Spec (CommRingCat.of F))) = genericPoint W)
    (hr : r (genericPoint (Spec (CommRingCat.of F))) = genericPoint W)
    (h : q = r) : genericPointEval q hq = genericPointEval r hr := by
  subst r
  rfl

theorem atlas_functionField_eq (i j : I) : atlasFunctionField A i = atlasFunctionField A j := by
  have h : atlasGeneric A i = atlasGeneric A j := A.glue i j
  have he : atlasGenericEval A i = atlasGenericEval A j :=
    generic_eval_congr (atlasGeneric A i) (atlasGeneric A j)
      (atlas_generic_point A i) (atlas_generic_point A j) h
  apply RingEquiv.ext
  intro x
  change atlasGenericEval A i x = atlasGenericEval A j x
  rw [he]

theorem atlas_functionField_chart (i j : I) (x : A.RingAt j) :
    atlasFunctionField A i (atlasChartValue A j x) = A.ρ j x := by
  rw [atlas_functionField_eq A i j]
  exact atlas_generic_eval_chart A j x
end SelmerRank.HigherRecord
