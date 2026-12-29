import SelmerRank.SpecialLinearChart
import SelmerRank.TernaryCubicCoordinates

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

/-- The eight chart coordinates come from the six off-diagonal and
two conjugate transvections in SL₃. -/
def cubicChartIndex : SLChartIndex 2 ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by decide)

def cubicSLMatrix : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 8) R) :=
  slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun i=>X (cubicChartIndex i))

theorem cubicSLMatrix_det : (cubicSLMatrix (R:=R)).det=1 := slChart_det _ _

/-- Polynomial coordinates of the actual ternary cubic action.
The determinant twist specializes to 1 on this chart. -/
def cubicSLChart (a : Fin 10→R) (i : Fin 10) : MvPolynomial (Fin 8) R :=
  (bind₁ (fun j : Fin 3=>∑ l : Fin 3,C ((cubicSLMatrix (R:=R)) j l)*X l)
    (ternaryCubicOfCoeffs (fun j=>C (a j)))).coeff (cubicCoefficientMonomial i)

theorem cubicSLChart_map {S : Type} [CommRing S] (φ : R→+*S) (a : Fin 10→R) (t : Fin 8→S)
    (i : Fin 10) :
    eval t (map φ (cubicSLChart a i)) =
    (bind₁ (fun j : Fin 3=>∑ l : Fin 3,C ((slChart (Finset.univ (α:=SLChartIndex 2)).toList
        (fun j=>t (cubicChartIndex j))) j l)*X l)
      (ternaryCubicOfCoeffs (fun j=>φ (a j)))).coeff (cubicCoefficientMonomial i) := by
  let ψ : MvPolynomial (Fin 8) R→+*S := MvPolynomial.eval₂Hom φ t
  have hm : (cubicSLMatrix (R:=R)).map ψ =
      slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j)) := by
    rw [cubicSLMatrix,slChart_map]
    simp [ψ]
  unfold cubicSLChart
  rw [eval_map]
  change ψ ((bind₁ _ _ : MvPolynomial (Fin 3) (MvPolynomial (Fin 8) R)).coeff (cubicCoefficientMonomial i))=_
  rw [←coeff_map ψ,map_bind₁]
  have hcoeff : map ψ (ternaryCubicOfCoeffs (fun j=>C (a j))) =
      ternaryCubicOfCoeffs (fun j=>φ (a j)) := by
    simp [ternaryCubicOfCoeffs,ψ]
  rw [hcoeff]
  have hf : (fun j : Fin 3=>map ψ (∑ l : Fin 3,C ((cubicSLMatrix (R:=R)) j l)*X l)) =
      (fun j : Fin 3=>∑ l : Fin 3,C ((slChart (Finset.univ (α:=SLChartIndex 2)).toList
        (fun j=>t (cubicChartIndex j))) j l)*X l) := by
    funext j
    simp only [map_sum,map_mul,map_C,map_X]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun x=>C x*X l) (congrArg (fun M : Matrix (Fin 3) (Fin 3) S=>M j l) hm)
  rw [hf]

theorem cubicSLChart_action {k : Type} [Field k] (φ : R→+*k)
    (a : Fin 10→R) (t : Fin 8→k) (i : Fin 10) :
    eval t (map φ (cubicSLChart a i)) =
      ((TernaryCubic.ofCoordinates (fun j=>φ (a j))).transform
        (slChart (Finset.univ (α:=SLChartIndex 2)).toList
          (fun j=>t (cubicChartIndex j)))).coordinates i := by
  rw [cubicSLChart_map]
  simp [TernaryCubic.coordinates,TernaryCubic.ofCoordinates,TernaryCubic.transform,
    slChart_det,matrixSubstitution]
  rfl

end SelmerRank
