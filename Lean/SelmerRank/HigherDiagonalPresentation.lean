import SelmerRank.HigherGraphDiagonalHeight

/-! Local equations for the exceptional divisor of the diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
variable {n : ℕ}

def diagonalEquation : SchemeChartIndex n → BaseRing n
  | .inl p => X p.j
  | .inr (.inl p) => X p.j
  | .inr (.inr _) => 1

def diagonalCoefficient (i : SchemeChartIndex n) : FunctionField n :=
  chartValue i (diagonalEquation i)


theorem diagonal_local (i : SchemeChartIndex n) :
    let φ := algebraMap (BaseRing n) (ChartRing i)
    Associated (φ (chartFrame i).minorPivot)
      (φ (chartFrame i).linesPivot * φ (diagonalEquation i)) := by
  rcases i with p | (p | ⟨k,hk⟩)
  · dsimp only [chartFrame,diagonalEquation]
    rw [Pivot.finite_minor,Pivot.finite_lines,map_mul,map_mul]
  · dsimp only [chartFrame,diagonalEquation]
    rw [BaseFrame.flip_minor,BaseFrame.flip_lines,Pivot.finite_minor,Pivot.finite_lines,
      map_neg,map_neg,map_mul,map_mul,neg_mul]
  · dsimp only [chartFrame,diagonalEquation]
    let φ := algebraMap (BaseRing n) (ChartRing (.inr (.inr ⟨k,hk⟩)))
    have hu : IsUnit (φ ((mixedFrame k).linesPivot * (mixedFrame k).minorPivot)) := by
      rw [mixedFrame_pivot]
      exact IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul,IsUnit.mul_iff] at hu
    rw [map_one,mul_one]
    exact (associated_one_iff_isUnit.mpr hu.2).trans (associated_one_iff_isUnit.mpr hu.1).symm


theorem diagonal_presentation (n : ℕ) :
    Presents (n := n) diagonalWeight diagonalCoefficient 1 := by
  refine ⟨one_ne_zero,fun i => ?_⟩
  obtain ⟨u,hu⟩ := (diagonal_local i).symm
  have h : chartValue i (chartFrame i).linesPivot * diagonalCoefficient i *
      chartEmbedding i u = chartValue i (chartFrame i).minorPivot := by
    simpa only [chartValue,diagonalCoefficient,RingHom.comp_apply,map_mul] using
      congrArg (chartEmbedding i) hu
  rw [chartValue_minor,chartValue_lines] at h
  obtain ⟨hb,hl,hm⟩ := key_ne i
  refine ⟨u,?_⟩
  simp only [diagonalWeight,ProjectiveWeight.pivot,zpow_neg,zpow_ofNat]
  field_simp at h ⊢
  exact h

theorem full_log_presentation (hn : 2 ≤ n) :
    Presents ((logWeight n).tensor diagonalWeight)
      (volumeCoefficient * reducedCoefficient * diagonalCoefficient) (genericMarks n) := by
  simpa only [mul_one] using (log_presentation hn).tensor (diagonal_presentation n)


def fullRows (p : Pivot n) : TriangularBoundary n where
  row a := p.boundaryRow a * (if a = p.j then X a else 1)
  level := p.boundaryLevel
  triangular a b hab h := by
    rw [pderiv_mul,p.triangular_row _ _ hab h]
    split <;> simp [pderiv_X,hab]
  transverse a := by
    by_cases ha : a = p.j
    · subst a
      rw [ite_eq_left rfl]
      apply coprime_derivative_mul _ (p.transverse_row _) (by simp [isCoprime_one_right])
      refine ⟨1,-((X p.i - 1) + X p.i + (X p.i - 1)*X p.i*X p.j),?_⟩
      simp [Pivot.boundaryRow,p.ne.symm,Pivot.w,Pivot.u,Pivot.e]
      ring
    · rw [ite_eq_right ha,mul_one]
      exact p.transverse_row _

def fullBoundaryRows : SchemeChartIndex n → TriangularBoundary n
  | .inl p | .inr (.inl p) => fullRows p
  | .inr (.inr _) => mixedBoundary n

theorem full_rows_equation (i : SchemeChartIndex n) :
    (fullBoundaryRows i).equation = (chartRows i).equation * diagonalEquation i := by
  have he (p : Pivot n) : (fullRows p).equation = p.chartBoundary.equation * X p.j := by
    change (∏ a, p.boundaryRow a * (if a = p.j then X a else 1)) = (∏ a, p.boundaryRow a) * X p.j
    rw [Finset.prod_mul_distrib]
    simp
  rcases i with p | (p | k)
  · exact he p
  · exact he p
  · simp [fullBoundaryRows,chartRows,diagonalEquation]

theorem full_rows_radical (i : SchemeChartIndex n) :
    (Ideal.span {(chartRows i).equation * diagonalEquation i}).IsRadical := by
  rw [← full_rows_equation]
  exact (fullBoundaryRows i).radical

theorem full_rows_crossings (i : SchemeChartIndex n) (P : PrimeSpectrum (BaseRing n)) :
    CrossingsAt ((chartRows i).equation * diagonalEquation i) P := by
  rw [← full_rows_equation]
  exact (fullBoundaryRows i).crossings P

end SelmerRank.HigherRecord
