import SelmerRank.GraphContactCount

set_option autoImplicit false
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory MvPolynomial
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph

/-- Fixed-extension, projective-presentation interface to OpenAI Theorem A.
This is the number-field analogue of Conductor.Diagonal.OpenAITheoremA.
All heights and contact sums here are relative to K. The degree bound over
Q is [K:Q]; the discriminant of the fixed field is absorbed into C, as
is the bounded change of the counting function on descending to a field
of definition inside K. `fixedExtension_of_supportBound` handles this
transfer. The upstream Weil metrics are compared to the presentation
in the closed-point application. -/
def OpenAITheoremAForFixedExtension (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {W : Scheme.{0}} (π : W ⟶ rationalBase) (B : W.IdealSheafData) (n : ℕ),
    Vojta.ProjectivePair π B n → ∀ M : Vojta.Model π B,
    ∀ {F : Type} [Field F] [Algebra ℚ F] {I : Type} [Finite I]
      (A : CartierAtlas W F I n) (H L : A.Difference),
      A.IsLogCanonical H.frame B → A.BigBySections L.frame →
      ∀ ε : ℚ, 0 < ε →
        ∃ (Z : Set W) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ Set.range B.subschemeι ⊆ Z ∧
          ∀ P : fieldBase K ⟶ W, P ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) →
            P (IsLocalRing.closedPoint K) ∉ Z →
            fieldDifferenceHeight H P ≤ fieldModelCount M P + (ε:ℝ)*fieldDifferenceHeight L P + C

variable {K : Type} [Field K] [NumberField K]

theorem spacingHeight_log_identity (τ : ℝ) (u : K) :
    Real.log (spacingHeight τ u * Height.mulHeight₁ u^(-τ)) =
      Real.log (markedRadical u) - (1-τ)*Real.log (Height.mulHeight₁ u) := by
  rw [Real.log_mul (spacingHeight_pos _ _).ne' (Real.rpow_pos_of_pos (Height.mulHeight₁_pos _) _).ne',
    spacingHeight,Real.log_div (show markedRadical u ≠ 0 from (primeSetNorm_pos _).ne') (Real.rpow_pos_of_pos (Height.mulHeight₁_pos _) _).ne',
    Real.log_rpow (Height.mulHeight₁_pos _),Real.log_rpow (Height.mulHeight₁_pos _)]
  ring

theorem graph_relative_inequality (hA : OpenAITheoremAForFixedExtension K) {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {τ : ℚ} (hτ : 0 < τ) :
    ∃ (Z : Set (scheme n)) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (x : Fin n → K) (hx : affine x ≠ 0), (∀ i, x i ≠ 0 ∧ x i ≠ 1) →
        fieldGraphPoint x hx ∉ Z →
        ((n:ℝ)-2)*graphExceptionalHeight x ≤
          (∑ i, Real.log (spacingHeight (τ:ℝ) (x i) * Height.mulHeight₁ (x i)^(-(τ:ℝ)))) + C := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨Z,C,hZ,hproper,_,h⟩ := hA (toSpec n) (boundaryIdeal n) n
    (vojtaPair hn') (vojtaModel n) (atlas n) _ _
      (log_difference_isLogCanonical hn') (base_difference_big n) τ hτ
  refine ⟨Z,C,hZ,hproper,?_⟩
  intro x hx hreg hne
  have hp := h (fieldGraphMorphism x hx) (fieldGraphMorphism_over x hx) (by
    exact fun hm => hne ((fieldGraphMorphism_apply x hx (IsLocalRing.closedPoint K)) ▸ hm))
  rw [fieldLogWeight_height hn',fieldBaseWeight_height] at hp
  have hc := graphCount_le_radical x hx hreg
  rw [graphLogHeight] at hp
  simp_rw [spacingHeight_log_identity,Finset.sum_sub_distrib,← Finset.mul_sum,← Height.logHeight₁_eq_log_mulHeight₁]
  change _ ≤ (∑ i, Real.log (markedRadical (x i)))-(1-(τ:ℝ))*graphBaseHeight x+C
  linarith

/-- Apply the verified Q graph to fixed K-valued points. The marked
boundary (without the second exceptional component) gives n-2, which
is sufficient for spacing at any s>1. -/
theorem chartDiagonal_of_fixedExtension (hA : OpenAITheoremAForFixedExtension K)
    (v : FinitePrime K) {n : ℕ} (hn : 3 ≤ n) {τ : ℚ} (hτ : 0 < τ) :
    ChartDiagonalInequality v n 2 (τ:ℝ) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨Z,C,hZ,hproper,h⟩ := graph_relative_inequality hA hn hτ
  obtain ⟨f,hf,hpoly⟩ := fieldGraph_exceptional_polynomial (K := K) Z hZ hproper
  let j : Fin n := ⟨1,by omega⟩
  have hj : j ≠ 0 := by simp [j,Fin.ext_iff]
  let g := (X j-X 0 : MvPolynomial (Fin n) K)*f
  have hg : g ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (fun he => hj (X_injective he))) hf
  let C' := C+((n:ℝ)-2)*(Module.finrank ℚ K:ℝ)*Real.log 4
  refine ⟨g,C',hg,?_⟩
  intro x c hx hne k hk hke
  have he : (x j-x 0)*eval x f ≠ 0 := by simpa [g] using hne
  have hd : ∃ i j, x i ≠ x j := ⟨j,0,sub_ne_zero.mp (left_ne_zero_of_mul he)⟩
  have hreg (i : Fin n) : x i ≠ 0 ∧ x i ≠ 1 := ⟨(hx i).1,(hx i).2.1⟩
  have ha := graphAffine_ne_zero x hreg hd
  have hz := hpoly x ha (right_ne_zero_of_mul he)
  have hineq := h x ha hreg hz
  obtain ⟨i,j,hd',heq⟩ := chart_exceptionalFactor_eq v c x hx hd k hk hke
  refine ⟨i,j,hd',?_⟩
  have hexc := graphExceptionalHeight_lower x hreg hd (FinitePlace.mk v)
  rw [heq] at hexc
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hexc (show 0 ≤ (n:ℝ)-2 by linarith)
  let l := Real.log (primeNorm v ^ (-(k:ℤ)) /
    FinitePlace.mk v (chartCoordinate c (x i)-chartCoordinate c (x j)))
  change ((n:ℝ)-2)*(l-(Module.finrank ℚ K:ℝ)*Real.log 4) ≤ _ at hmul
  change ((n:ℝ)-2)*l ≤
    (∑ i, Real.log (spacingHeight (τ:ℝ) (x i)*Height.mulHeight₁ (x i)^(-(τ:ℝ)))) + C'
  calc
    _ = ((n:ℝ)-2)*(l-(Module.finrank ℚ K:ℝ)*Real.log 4) +
      ((n:ℝ)-2)*(Module.finrank ℚ K:ℝ)*Real.log 4 := by ring
    _ ≤ ((n:ℝ)-2)*graphExceptionalHeight x + ((n:ℝ)-2)*(Module.finrank ℚ K:ℝ)*Real.log 4 :=
      add_le_add_left hmul _
    _ ≤ _ := by dsimp [C']; linarith only [hineq]

theorem chartDiagonalInput_of_fixedExtension (hA : OpenAITheoremAForFixedExtension K) :
    ChartDiagonalInput K 2 := by
  obtain ⟨v⟩ := finitePrime_nonempty (K := K)
  exact ⟨v,fun n hn _ τ hτ _ => chartDiagonal_of_fixedExtension hA v hn hτ⟩

theorem markedSeriesConvergence_of_fixedExtension (hA : OpenAITheoremAForFixedExtension K) :
    MarkedSeriesConvergence K :=
  markedSeriesConvergence_of_chartDiagonal (chartDiagonalInput_of_fixedExtension hA)

end SelmerRank
