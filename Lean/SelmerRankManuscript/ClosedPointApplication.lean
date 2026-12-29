import SelmerRankManuscript.CountingComparison
import SelmerRank.HigherAtlasFrames
import OAI.NumberTheory.Vojta.Geometry.Height.ClosedPointBound

/-! Apply `ClosedPointTruncatedBound` over ℚ with degree bound `[K : ℚ]`.
The atlas supplies the two heights, and `reduction_count` accounts for the
normalization by the degree of the point field. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
    {W : Scheme.{0}} {π : W ⟶ rationalBase} {B : W.IdealSheafData}
    {F : Type} [Field F] {I : Type} {n : ℕ}
    (A : CartierAtlas W F I n) (M : Vojta.Model π B) (H L : A.Difference)

def atlasHeight (D : A.Difference) (x : W) : ℝ :=
  absoluteSystemHeight A D.pos x - absoluteSystemHeight A D.neg x

theorem closed_point_application (h : ClosedPointTruncatedBound)
    (pair : Vojta.ProjectivePair π B n)
    (nc : NC π (Set.range B.subschemeι)) (bigLine : W.Line) (hb : Big bigLine)
    (hc : IsWeil (logCanonical π (Set.range B.subschemeι)) (atlasHeight A H))
    (ha : IsWeil bigLine (atlasHeight A L)) (ε : ℚ) (hε : 0 < ε) :
    ∃ (Z : Set W) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ Set.range B.subschemeι ⊆ Z ∧
      ∀ (E : IntermediateField ℚ K) (x : fieldBase E ⟶ W), Mono x →
        x (IsLocalRing.closedPoint E) ∉ Z → Module.finrank ℚ E ≤ Module.finrank ℚ K →
        absoluteDifferenceHeight A H (x (IsLocalRing.closedPoint E)) ≤
          Real.log |(NumberField.discr E : ℝ)| / Module.finrank ℚ E +
          fieldModelCount M x / Module.finrank ℚ E +
          (ε:ℝ)*absoluteDifferenceHeight A L (x (IsLocalRing.closedPoint E)) + C := by
  let : IsIntegral W := pair.integral
  let : IsProper π := pair.proper
  let : SmoothOfRelativeDimension n π := pair.smooth
  let : Smooth π := SmoothOfRelativeDimension.smooth (n := n) π
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨Z, hz, hp, hs, C, he⟩ := h (K := ℚ) π _ nc (reductionModel M) bigLine hb
    _ _ hc ha (Module.finrank ℚ K) hd ε (by exact_mod_cast hε)
  refine ⟨Z, C, hz, hp, hs, fun E x hx hZ hdeg => ?_⟩
  have hi := he (F := E) ⟨x⟩ hZ (by simpa using hdeg)
  rw [absolute_system_difference A H x, absolute_system_difference A L x]
  rw [reduction_count M x] at hi
  exact hi

end SelmerRank.HigherRecord
