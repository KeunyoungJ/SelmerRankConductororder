import SelmerRank.AtlasSupportHeight

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical NumberField

namespace SelmerRank
open Conductor.Diagonal Conductor.Diagonal.Graph

/-- The remaining closed-point bound, with the actual normalized height
on the support and the actual integral-model contact count. -/
def ClosedPointSupportBound (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {W : Scheme.{0}} (π : W ⟶ rationalBase) (B : W.IdealSheafData) (n : ℕ),
    Vojta.ProjectivePair π B n → ∀ M : Vojta.Model π B,
    ∀ {F : Type} [Field F] [Algebra ℚ F] {I : Type} [Finite I]
      (A : CartierAtlas W F I n) (H L : A.Difference),
      A.IsLogCanonical H.frame B → A.BigBySections L.frame →
      ∀ ε : ℚ, 0 < ε →
        ∃ (Z : Set W) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ Set.range B.subschemeι ⊆ Z ∧
          ∀ (E : IntermediateField ℚ K) (x : fieldBase E ⟶ W), Mono x →
            x (IsLocalRing.closedPoint E) ∉ Z → Module.finrank ℚ E ≤ Module.finrank ℚ K →
            supportDifferenceHeight A K H (x (IsLocalRing.closedPoint E)) ≤
              Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E +
              fieldModelCount M x / Module.finrank ℚ E +
              (ε:ℝ)*supportDifferenceHeight A K L (x (IsLocalRing.closedPoint E)) + C

variable {K : Type} [Field K] [NumberField K]

theorem closedPointPresentation_of_supportBound (h : ClosedPointSupportBound K) :
    ClosedPointPresentation K := by
  intro W π B n hpair M F _ _ I _ A H L hH hL
  refine ⟨supportDifferenceHeight A K H,supportDifferenceHeight A K L,0,0,fun P => ?_,?_⟩
  · rw [supportDifferenceHeight_mul_degree A H P,supportDifferenceHeight_mul_degree A L P,add_zero,add_zero]
    exact ⟨le_rfl,le_rfl⟩
  · exact h π B n hpair M A H L hH hL

/-- The field extension and contact-count comparison are both proved in
the project. Only the closed-point theorem using the identified heights
and model is required here. -/
theorem fixedExtension_of_supportBound (h : ClosedPointSupportBound K) :
    OpenAITheoremAForFixedExtension K :=
  fixedExtension_of_closedPoints (closedPointPresentation_of_supportBound h)
    (relativeContactBound_of_contactFinite contactFinite_proved)

theorem markedSeriesConvergence_of_supportBound (h : ClosedPointSupportBound K) :
    MarkedSeriesConvergence K :=
  markedSeriesConvergence_of_fixedExtension (fixedExtension_of_supportBound h)

end SelmerRank
