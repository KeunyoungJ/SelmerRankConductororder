import SelmerRank.ClosedPointDescent

/-! Transfer of OpenAI/math, Geometry.closedPointTruncatedBound
(25d68c071b4859f800ddbe07a3d51f37830104d2). The presentation and contact
comparisons are supplied by `fixedExtension_of_supportBound`. -/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace SelmerRank
open Conductor.Diagonal Conductor.Diagonal.Graph

/-- The two one-sided height comparisons suffice. The two absolute
heights on the scheme are evaluated at the support, also over K. The
bound for monomorphic points still needs the upstream line bundles,
normal crossings and counting model comparison. -/
def ClosedPointPresentation (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {W : Scheme.{0}} (π : W ⟶ rationalBase) (B : W.IdealSheafData) (n : ℕ),
    Vojta.ProjectivePair π B n → ∀ M : Vojta.Model π B,
    ∀ {F : Type} [Field F] [Algebra ℚ F] {I : Type} [Finite I]
      (A : CartierAtlas W F I n) (H L : A.Difference),
      A.IsLogCanonical H.frame B → A.BigBySections L.frame →
      ∃ (k a : W → ℝ) (b₁ b₂ : ℝ),
        (∀ P : fieldBase K ⟶ W,
          fieldDifferenceHeight H P ≤ (Module.finrank ℚ K:ℝ)*k (P (IsLocalRing.closedPoint K)) + b₁ ∧
          (Module.finrank ℚ K:ℝ)*a (P (IsLocalRing.closedPoint K)) ≤ fieldDifferenceHeight L P + b₂) ∧
        ∀ ε : ℚ, 0 < ε →
          ∃ (Z : Set W) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ Set.range B.subschemeι ⊆ Z ∧
            ∀ (E : IntermediateField ℚ K) (x : fieldBase E ⟶ W), Mono x →
              x (IsLocalRing.closedPoint E) ∉ Z → Module.finrank ℚ E ≤ Module.finrank ℚ K →
              k (x (IsLocalRing.closedPoint E)) ≤
                Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E +
                fieldModelCount M x / Module.finrank ℚ E +
                (ε:ℝ)*a (x (IsLocalRing.closedPoint E)) + C

/-- Truncated counts have no ramification multiplicities. Only this
direction is needed and the bounded error may depend on E, K and M. -/
def RelativeContactBound (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {W : Scheme.{0}} {π : W ⟶ rationalBase} {B : W.IdealSheafData}
    (M : Vojta.Model π B) (E : IntermediateField ℚ K),
    ∃ b : ℝ, ∀ x : fieldBase E ⟶ W, x (IsLocalRing.closedPoint E) ∉ Set.range B.subschemeι →
      (Module.finrank E K:ℝ)*fieldModelCount M x ≤ fieldModelCount M (extendFieldPoint E x) + b

variable {K : Type} [Field K] [NumberField K]

theorem fixedExtension_of_closedPoints (hc : ClosedPointPresentation K)
    (hct : RelativeContactBound K) : OpenAITheoremAForFixedExtension K := by
  intro W π B n hpair M F _ _ I _ A H L hH hL ε hε
  obtain ⟨k,a,b₁,b₂,hcmp,hi⟩ := hc π B n hpair M A H L hH hL
  obtain ⟨Z,C,hZ,hp,hB,ht⟩ := hi ε hε
  obtain ⟨D,hD⟩ := subfield_discriminants_bounded K
  let := Field.finite_intermediateField_of_exists_primitive_element ℚ K
    (Field.exists_primitive_element ℚ K)
  choose b hb using hct M
  obtain ⟨T,hT⟩ := (Set.finite_range b).bddAbove
  let d := (Module.finrank ℚ K:ℝ)
  refine ⟨Z,d*(D+C)+T+b₁+(ε:ℝ)*b₂,hZ,hp,hB,?_⟩
  intro P _ hz
  obtain ⟨E,x,hx,rfl⟩ := fieldPoint_mono_descent A P
  rw [extendFieldPoint_support] at hz
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have he : (0:ℝ) < Module.finrank ℚ E := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  have hdeg : Module.finrank ℚ E ≤ Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ E K]
    exact Nat.le_mul_of_pos_right _ (Module.finrank_pos (R := E) (M := K))
  have hcount : d * (fieldModelCount M x / Module.finrank ℚ E) ≤
      fieldModelCount M (extendFieldPoint E x) + T := by
    have hde : d = (Module.finrank ℚ E:ℝ)*Module.finrank E K := by
      dsimp [d]
      exact_mod_cast (Module.finrank_mul_finrank ℚ E K).symm
    rw [hde,mul_comm (Module.finrank ℚ E:ℝ),mul_assoc,mul_div_cancel₀ _ he.ne']
    exact (hb E x (fun h => hz (hB h))).trans (add_le_add le_rfl (hT (Set.mem_range_self E)))
  obtain ⟨h₁,h₂⟩ := hcmp (extendFieldPoint E x)
  rw [extendFieldPoint_support] at h₁ h₂
  have hε' : 0 ≤ (ε:ℝ) := by exact_mod_cast hε.le
  have hmain := mul_le_mul_of_nonneg_left (ht E x hx hz hdeg) hd.le
  have hdisc := mul_le_mul_of_nonneg_left (hD E) hd.le
  dsimp [d] at *
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hε',hcount,hmain,hdisc]

theorem markedSeriesConvergence_of_closedPoints (hc : ClosedPointPresentation K)
    (hct : RelativeContactBound K) : MarkedSeriesConvergence K :=
  markedSeriesConvergence_of_fixedExtension (fixedExtension_of_closedPoints hc hct)

end SelmerRank
