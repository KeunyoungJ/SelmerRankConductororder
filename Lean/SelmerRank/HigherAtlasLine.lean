import SelmerRank.HigherAtlasFrames

/-! Generic coefficients of the atlas line and its regular sections.
The normalization uses the chosen chart at the generic point. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {W : Scheme.{0}} [IsIntegral W] {F : Type} [Field F]
    {I C : Type} {n : ℕ} (A : CartierAtlas W F I n)

def atlasCoefficient (k : I) (frame : I → F) (x : W) : W.functionField :=
  (atlasFunctionField A k).symm (frame (atlasIndex A (genericPoint W))) /
    (atlasFunctionField A k).symm (frame (atlasIndex A x))

theorem atlas_coefficient_generic (k : I) (frame : I → F) (h : ∀ i, frame i ≠ 0) :
    atlasCoefficient A k frame (genericPoint W) = 1 :=
  div_self ((map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr (h _))

theorem atlas_coefficient_independent (k l : I) (frame : I → F) (x : W) :
    atlasCoefficient A k frame x = atlasCoefficient A l frame x := by
  rw [atlasCoefficient,atlasCoefficient,atlas_functionField_eq A k l]

theorem system_coefficient (k i : I) (L : A.System C) (x : W)
    (hi : x ∈ Set.range (A.incl i)) :
    algebraMap _ W.functionField (systemFrame A k i L x).val =
      atlasCoefficient A k L.generator x *
        @algebraMap (W.presheaf.stalk (genericPoint W)) W.functionField _ _
          (stalkFunctionFieldAlgebra W _) (systemFrame A k i L (genericPoint W)).val := by
  refine (system_frame_value A k i L x hi).trans ?_
  refine Eq.trans ?_ (congrArg (atlasCoefficient A k L.generator x * ·)
    (system_frame_value A k i L (genericPoint W) (atlas_generic_mem A i)).symm)
  change systemGenerator A k L i / systemGenerator A k L (atlasIndex A x) =
    systemGenerator A k L (atlasIndex A (genericPoint W)) / systemGenerator A k L (atlasIndex A x) *
      (systemGenerator A k L i / systemGenerator A k L (atlasIndex A (genericPoint W)))
  field_simp [system_generator_ne]

theorem system_section_generic (k : I) (L : A.System C) (c : C) (x : W) :
    algebraMap _ W.functionField (systemSection A k L c x) =
      atlasCoefficient A k L.generator x *
        @algebraMap (W.presheaf.stalk (genericPoint W)) W.functionField _ _
          (stalkFunctionFieldAlgebra W _) (systemSection A k L c (genericPoint W)) := by
  refine (system_section_value A k L c x).trans ?_
  refine Eq.trans ?_ (congrArg (atlasCoefficient A k L.generator x * ·)
    (system_section_value A k L c (genericPoint W)).symm)
  change _ = systemGenerator A k L (atlasIndex A (genericPoint W)) / systemGenerator A k L (atlasIndex A x) *
    ((atlasFunctionField A k).symm (L.sectionValue c) / systemGenerator A k L (atlasIndex A (genericPoint W)))
  field_simp [system_generator_ne]

theorem difference_coefficient (k : I) (L : A.Difference) (x : W) :
    atlasCoefficient A k L.frame x =
      atlasCoefficient A k L.pos.generator x / atlasCoefficient A k L.neg.generator x := by
  simp only [atlasCoefficient,CartierAtlas.Difference.frame,map_div₀]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring


def atlasGenericSection (k : I) (frame : I → F) (s : F) : W.functionField :=
  (atlasFunctionField A k).symm s /
    (atlasFunctionField A k).symm (frame (atlasIndex A (genericPoint W)))

theorem atlas_coefficient_regular (k : I) (frame : I → F) (h : ∀ i, frame i ≠ 0)
    (s : F) (hs : A.Regular frame s) (x : W) :
    ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
      atlasCoefficient A k frame x * atlasGenericSection A k frame s := by
  obtain ⟨y,hy⟩ := atlas_index_mem A x
  let i := atlasIndex A x
  have he : atlasCoefficient A k frame x * atlasGenericSection A k frame s =
      (atlasFunctionField A k).symm s / (atlasFunctionField A k).symm (frame i) := by
    have hn : (atlasFunctionField A k).symm (frame (atlasIndex A (genericPoint W))) ≠ 0 :=
      (map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr (h _)
    unfold atlasCoefficient atlasGenericSection
    dsimp only [i]
    field_simp
  rw [he]
  rw [←hy]
  exact atlas_regular_stalk A k i y frame s hs

theorem atlas_section_ratios [Algebra ℚ F] (k : I) (frame : I → F) (h : ∀ i, frame i ≠ 0)
    (hb : A.BigBySections frame) (B : Subfield W.functionField)
    (hB : ∀ a b : W.functionField, b ≠ 0 →
      (∀ x : W, ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
        atlasCoefficient A k frame x * a) →
      (∀ x : W, ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
        atlasCoefficient A k frame x * b) → a / b ∈ B) : B = ⊤ := by
  apply atlas_ratios_generate A k frame hb
  intro r s hr hs hn
  have h₀ : (atlasFunctionField A k).symm (frame (atlasIndex A (genericPoint W))) ≠ 0 :=
    (map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr (h _)
  have h₁ : (atlasFunctionField A k).symm s ≠ 0 :=
    (map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr hn
  have he := hB (atlasGenericSection A k frame r) (atlasGenericSection A k frame s)
    (div_ne_zero h₁ h₀) (atlas_coefficient_regular A k frame h r hr)
    (atlas_coefficient_regular A k frame h s hs)
  rw [atlasGenericSection,atlasGenericSection,div_div_div_cancel_right₀ h₀] at he
  exact he

theorem difference_section_ratios [Algebra ℚ F] (k : I) (L : A.Difference)
    (hb : A.BigBySections L.frame) (B : Subfield W.functionField)
    (hB : ∀ a b : W.functionField, b ≠ 0 →
      (∀ x : W, ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
        (atlasCoefficient A k L.pos.generator x / atlasCoefficient A k L.neg.generator x) * a) →
      (∀ x : W, ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
        (atlasCoefficient A k L.pos.generator x / atlasCoefficient A k L.neg.generator x) * b) →
      a / b ∈ B) : B = ⊤ := by
  apply atlas_section_ratios A k L.frame (fun i => div_ne_zero (L.pos.ne i) (L.neg.ne i)) hb
  simpa only [difference_coefficient] using hB

end SelmerRank.HigherRecord
