import SelmerRank.HigherAbsoluteHeight

/-! Compare a pair of generated systems to any choice of heights
with uniform projective errors. The two constants are independent
of the field of definition of the point. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {W : Scheme.{0}} {F : Type} [Field F] {I : Type} {n : ℕ} {A : CartierAtlas W F I n}

def SystemHeightError {C : Type} [Finite C] (L : A.System C) (h : W → ℝ) (B : ℝ) : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {P : fieldBase E ⟶ W}
    (p : FieldAtlasLift A P),
    |h (P (IsLocalRing.closedPoint E)) -
      Height.logHeight (fieldSystemVector L p) / Module.finrank ℚ E| ≤ B

theorem difference_height_error (L : A.Difference) (h₁ h₂ : W → ℝ) (B₁ B₂ : ℝ)
    (ha : SystemHeightError L.pos h₁ B₁) (hb : SystemHeightError L.neg h₂ B₂)
    {E : Type} [Field E] [NumberField E] (P : fieldBase E ⟶ W) :
    |h₁ (P (IsLocalRing.closedPoint E)) - h₂ (P (IsLocalRing.closedPoint E)) -
      absoluteDifferenceHeight A L (P (IsLocalRing.closedPoint E))| ≤ B₁+B₂ := by
  let p := fieldAtlasLift A P
  rw [absolute_height_eq,fieldDifferenceHeight,sub_div,fieldSystemHeight_eq L.pos p,
    fieldSystemHeight_eq L.neg p,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (ha p) (hb p))

theorem absolute_height_error_transfer {K : Type} [Field K] [NumberField K]
    {π : W ⟶ rationalBase} {B : W.IdealSheafData} (M : Vojta.Model π B)
    (H L : A.Difference) (h₁ h₂ l₁ l₂ : W → ℝ) (B₁ B₂ B₃ B₄ : ℝ)
    (hH₁ : SystemHeightError H.pos h₁ B₁) (hH₂ : SystemHeightError H.neg h₂ B₂)
    (hL₁ : SystemHeightError L.pos l₁ B₃) (hL₂ : SystemHeightError L.neg l₂ B₄)
    (ε : ℚ) (he : 0 < ε) (Z : Set W) (C : ℝ)
    (h : ∀ (E : IntermediateField ℚ K) (P : fieldBase E ⟶ W), Mono P →
      P (IsLocalRing.closedPoint E) ∉ Z → Module.finrank ℚ E ≤ Module.finrank ℚ K →
      h₁ (P (IsLocalRing.closedPoint E)) - h₂ (P (IsLocalRing.closedPoint E)) ≤
        Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E +
          fieldModelCount M P / Module.finrank ℚ E +
          (ε:ℝ)*(l₁ (P (IsLocalRing.closedPoint E)) - l₂ (P (IsLocalRing.closedPoint E))) + C) :
    ∀ (E : IntermediateField ℚ K) (P : fieldBase E ⟶ W), Mono P →
      P (IsLocalRing.closedPoint E) ∉ Z → Module.finrank ℚ E ≤ Module.finrank ℚ K →
      absoluteDifferenceHeight A H (P (IsLocalRing.closedPoint E)) ≤
        Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E +
          fieldModelCount M P / Module.finrank ℚ E +
          (ε:ℝ)*absoluteDifferenceHeight A L (P (IsLocalRing.closedPoint E)) +
          (C + (B₁+B₂) + (ε:ℝ)*(B₃+B₄)) := by
  intro E P hm hz hd
  have h₁' := (abs_le.mp (difference_height_error H h₁ h₂ B₁ B₂ hH₁ hH₂ P)).1
  have h₂' := (abs_le.mp (difference_height_error L l₁ l₂ B₃ B₄ hL₁ hL₂ P)).2
  linarith only [h₁',mul_le_mul_of_nonneg_left h₂' (show (0:ℝ) ≤ ε by exact_mod_cast he.le),
    h E P hm hz hd]

end SelmerRank.HigherRecord
