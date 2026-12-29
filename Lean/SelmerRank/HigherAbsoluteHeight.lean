import SelmerRank.ClosedPointSupportBound

/-! An absolute height on scheme points which works simultaneously
for every number field, including points outside a fixed extension. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {W : Scheme.{0}} {F : Type} [Field F] {I : Type} {n : ℕ} (A : CartierAtlas W F I n)

def absoluteDifferenceHeight (L : A.Difference) (w : W) : ℝ :=
  if h : ∃ r : ℝ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (P : fieldBase E ⟶ W),
      P (IsLocalRing.closedPoint E) = w ∧ r = fieldDifferenceHeight L P / Module.finrank ℚ E then
    h.choose else 0

theorem absolute_height_eq {E : Type} [Field E] [NumberField E] (L : A.Difference)
    (P : fieldBase E ⟶ W) :
    absoluteDifferenceHeight A L (P (IsLocalRing.closedPoint E)) =
      fieldDifferenceHeight L P / Module.finrank ℚ E := by
  have h : ∃ r : ℝ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (Q : fieldBase K ⟶ W),
      Q (IsLocalRing.closedPoint K) = P (IsLocalRing.closedPoint E) ∧
        r = fieldDifferenceHeight L Q / Module.finrank ℚ K := ⟨_,E,‹_›,‹_›,P,rfl,rfl⟩
  rw [absoluteDifferenceHeight,dite_eq_left h]
  obtain ⟨K,_,_,Q,hq,he⟩ := h.choose_spec
  exact he.trans (fieldDifferenceHeight_sameSupport A L Q P hq)

theorem absolute_height_subfield {K : Type} [Field K] [NumberField K] (L : A.Difference)
    (E : IntermediateField ℚ K) (P : fieldBase E ⟶ W) :
    absoluteDifferenceHeight A L (P (IsLocalRing.closedPoint E)) =
      supportDifferenceHeight A K L (P (IsLocalRing.closedPoint E)) :=
  (absolute_height_eq A L P).trans (supportDifferenceHeight_subfield A L E P).symm

theorem big_by_sections_top [Algebra ℚ F] (frame : I → F) (h : A.BigBySections frame)
    (B : Subfield F) (hB : ∀ (r s : F), A.Regular frame r → A.Regular frame s → s ≠ 0 → r/s ∈ B) :
    B = ⊤ := by
  obtain ⟨s,t,hs,hr,ht,_,he⟩ := h
  have hm (p : PolynomialRing n) : MvPolynomial.aeval (fun i => t i / s) p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C q => simp
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul,MvPolynomial.aeval_X]; exact B.mul_mem hp (hB _ _ (ht i) hr hs)
  refine top_unique fun z _ => ?_
  obtain ⟨p,q,_,hz⟩ := he z
  rw [hz]
  exact B.div_mem (hm p) (hm q)


def AbsolutePointHeightBound (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {W : Scheme.{0}} (π : W ⟶ rationalBase) (B : W.IdealSheafData) (n : ℕ),
    Vojta.ProjectivePair π B n → ∀ M : Vojta.Model π B,
    ∀ {F : Type} [Field F] [Algebra ℚ F] {I : Type} [Finite I]
      (A : CartierAtlas W F I n) (H L : A.Difference),
      A.IsLogCanonical H.frame B → A.BigBySections L.frame →
      ∀ ε : ℚ, 0 < ε →
        ∃ (Z : Set W) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ Set.range B.subschemeι ⊆ Z ∧
          ∀ (E : IntermediateField ℚ K) (x : fieldBase E ⟶ W), Mono x →
            x (IsLocalRing.closedPoint E) ∉ Z → Module.finrank ℚ E ≤ Module.finrank ℚ K →
            absoluteDifferenceHeight A H (x (IsLocalRing.closedPoint E)) ≤
              Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E +
              fieldModelCount M x / Module.finrank ℚ E +
              (ε:ℝ)*absoluteDifferenceHeight A L (x (IsLocalRing.closedPoint E)) + C

theorem support_bound_of_absolute {K : Type} [Field K] [NumberField K]
    (h : AbsolutePointHeightBound K) : ClosedPointSupportBound K := by
  intro W π B n hp M F _ _ I _ A H L hh hl ε he
  obtain ⟨Z,C,hz,hne,hb,ha⟩ := h π B n hp M A H L hh hl ε he
  refine ⟨Z,C,hz,hne,hb,fun E x hx hx' hd => ?_⟩
  rw [←absolute_height_subfield A H E x,←absolute_height_subfield A L E x]
  exact ha E x hx hx' hd


theorem absolute_height_mul_degree {E : Type} [Field E] [NumberField E] (L : A.Difference)
    (P : fieldBase E ⟶ W) :
    (Module.finrank ℚ E:ℝ)*absoluteDifferenceHeight A L (P (IsLocalRing.closedPoint E)) =
      fieldDifferenceHeight L P := by
  rw [absolute_height_eq,mul_comm]
  exact div_mul_cancel₀ _ (by exact_mod_cast Module.finrank_pos.ne')

end SelmerRank.HigherRecord
