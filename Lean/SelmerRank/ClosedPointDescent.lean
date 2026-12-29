import SelmerRank.FixedFieldVojta
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Factoring a field-valued point through a closed point for the
closed-point version of the truncated height inequality. -/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace SelmerRank

open Conductor.Diagonal

variable {K : Type} [Field K] [NumberField K] {W : Scheme.{0}}

def extendFieldPoint (E : IntermediateField ℚ K) (x : fieldBase E ⟶ W) :
    fieldBase K ⟶ W := Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ x

theorem extendFieldPoint_support (E : IntermediateField ℚ K) (x : fieldBase E ⟶ W) :
    extendFieldPoint E x (IsLocalRing.closedPoint K) = x (IsLocalRing.closedPoint E) := by
  change x _ = x _
  exact congrArg x (Subsingleton.elim _ _)

/-- The image algebra of the evaluation map on a chart is a field.
The induced morphism from its spectrum is a monomorphism. -/
theorem fieldPoint_mono_descent {F I : Type} [Field F] {n : ℕ}
    (A : CartierAtlas W F I n) (P : fieldBase K ⟶ W) :
    ∃ (E : IntermediateField ℚ K) (x : fieldBase E ⟶ W),
      Mono x ∧ extendFieldPoint E x = P := by
  let p := fieldAtlasLift A P
  let f := p.eval.toRatAlgHom
  let E : IntermediateField ℚ K := Algebra.IsAlgebraic.toIntermediateField f.range
  let g : A.RingAt p.index →+* E := f.rangeRestrict.toRingHom
  have hg : Function.Surjective g := f.rangeRestrict_surjective
  let i := Spec.map (CommRingCat.ofHom g)
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hg
  have ho := A.immersion p.index
  refine ⟨E,i ≫ A.incl p.index,inferInstance,?_⟩
  unfold extendFieldPoint i
  rw [← Category.assoc,← Spec.map_comp]
  exact p.fac

theorem subfield_discriminants_bounded (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, ∀ E : IntermediateField ℚ K,
      Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E ≤ B := by
  let := Field.finite_intermediateField_of_exists_primitive_element ℚ K
    (Field.exists_primitive_element ℚ K)
  let f := fun E : IntermediateField ℚ K =>
    Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  exact ⟨B,fun E => hB (Set.mem_range_self E)⟩

end SelmerRank
