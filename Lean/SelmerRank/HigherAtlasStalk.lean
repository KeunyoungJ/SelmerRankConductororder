import SelmerRank.HigherAtlasFunctionField
import Conductor.CartierHeight

/-! A chart section can be read in the local ring at any point of
its image. Its image in the common function field is the same
rational function used by the Cartier atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph

variable {W : Scheme.{0}} [IsIntegral W] {F : Type} [Field F] {I : Type} {n : ℕ}
    (A : CartierAtlas W F I n)

def atlasStalk (j : I) (y : A.Patch j) (x : A.RingAt j) :
    W.presheaf.stalk (A.incl j y) :=
  letI : IsOpenImmersion (A.incl j) := A.immersion j
  inv ((A.incl j).stalkMap y) (StructureSheaf.toStalk (CommRingCat.of (A.RingAt j)) y x)

theorem atlas_stalk_value (j : I) (y : A.Patch j) (x : A.RingAt j) :
    algebraMap (W.presheaf.stalk (A.incl j y)) W.functionField (atlasStalk A j y x) =
      atlasChartValue A j x := by
  let p := genericPoint (Spec (CommRingCat.of F))
  let t := W.presheaf.stalkCongr (Inseparable.of_eq (atlas_generic_point A j).symm)
  let f := A.incl j
  let g := A.generic j
  have : IsOpenImmersion f := A.immersion j
  let r := StructureSheaf.toStalk (CommRingCat.of (A.RingAt j)) (g p)
  have : IsDomain (A.RingAt j) := Function.Injective.isDomain _ (A.injective j)
  have hp : g p = genericPoint (A.Patch j) := by
    unfold g p
    rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    exact (RingHom.injective_iff_ker_eq_bot _).mp (A.injective j)
  have h : g p ⤳ y := hp.symm ▸ genericPoint_specializes y
  let h' := f.base.hom.map_specializes h
  have ht : genericPoint W ⤳ f (g p) :=
    (Inseparable.of_eq (atlas_generic_point A j).symm).le
  have he : W.presheaf.stalkSpecializes (genericPoint_specializes (f y)) =
      W.presheaf.stalkSpecializes h' ≫ t.inv := by
    change _ = W.presheaf.stalkSpecializes h' ≫ W.presheaf.stalkSpecializes ht
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  change W.presheaf.stalkSpecializes (genericPoint_specializes (f y)) (atlasStalk A j y x) =
    t.inv (inv (f.stalkMap (g p)) (r x))
  rw [he]
  apply congrArg (fun z => t.inv z)
  apply (ConcreteCategory.bijective_of_isIso (f.stalkMap (g p))).1
  refine (f.stalkSpecializes_stalkMap_apply (g p) y h (atlasStalk A j y x)).trans ?_
  have ha : f.stalkMap y (atlasStalk A j y x) =
    StructureSheaf.toStalk (CommRingCat.of (A.RingAt j)) y x :=
    Iso.inv_hom_id_apply (asIso (f.stalkMap y)) _
  have hb : f.stalkMap (g p) (inv (f.stalkMap (g p)) (r x)) = r x :=
    Iso.inv_hom_id_apply (asIso (f.stalkMap (g p))) _
  refine (congrArg (fun z => (A.Patch j).presheaf.stalkSpecializes h z) ha).trans
    (Eq.trans ?_ hb.symm)
  exact ConcreteCategory.congr_hom (StructureSheaf.toStalk_stalkSpecializes h) x


theorem atlas_stalk_eval (i j : I) (y : A.Patch j) (x : A.RingAt j) :
    atlasFunctionField A i
      (algebraMap (W.presheaf.stalk (A.incl j y)) W.functionField (atlasStalk A j y x)) =
      A.ρ j x := by
  rw [atlas_stalk_value,atlas_functionField_chart]

theorem atlas_regular_stalk (i j : I) (y : A.Patch j) (frame : I → F) (s : F)
    (h : A.Regular frame s) :
    ∃ z : W.presheaf.stalk (A.incl j y),
      algebraMap _ W.functionField z =
        (atlasFunctionField A i).symm s / (atlasFunctionField A i).symm (frame j) := by
  obtain ⟨x,hx⟩ := h j
  refine ⟨atlasStalk A j y x,?_⟩
  apply (atlasFunctionField A i).injective
  rw [atlas_stalk_eval,hx,map_div₀,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]

theorem atlas_section_stalk (i j : I) (y : A.Patch j) {C : Type} (L : A.System C) (c : C) :
    algebraMap _ W.functionField (atlasStalk A j y (L.entry j c)) =
      (atlasFunctionField A i).symm (L.sectionValue c) /
        (atlasFunctionField A i).symm (L.sectionValue (L.pivot j)) := by
  apply (atlasFunctionField A i).injective
  rw [atlas_stalk_eval,L.ratio,map_div₀,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]

end SelmerRank.HigherRecord
