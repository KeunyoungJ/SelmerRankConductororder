import SelmerRank.CubicChartLinear

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank

/-- The actual representation determinant of the SL chart is one. -/
theorem cubicActionChart_det {k : Type} [Field k] (t : Fin 8→k) :
    (cubicActionMatrix (slChart (Finset.univ (α:=SLChartIndex 2)).toList
      (fun j=>t (cubicChartIndex j)))).det=1 := by
  let P := MvPolynomial (Fin 8) k
  let g : Matrix (Fin 3) (Fin 3) P := cubicSLMatrix
  let A := cubicActionMatrix g
  let B := cubicActionMatrix (adjugate g)
  have hg : g.det=1 := cubicSLMatrix_det
  have hAB : A*B=1 := by
    change cubicActionMatrix g*cubicActionMatrix (adjugate g)=1
    rw [cubicActionMatrix_mul,adjugate_mul,hg,one_smul,cubicActionMatrix_one]
  have hg0 : g.map (eval 0)=1 := by
    dsimp [g,cubicSLMatrix]
    rw [slChart_map]
    change slChart _ (fun j=>eval (0:Fin 8→k) (X (cubicChartIndex j)))=1
    simp only [eval_X,Pi.zero_apply]
    exact slChart_zero _
  have hA0 : A.map (eval 0)=1 := by
    change (cubicActionMatrix g).map (eval 0)=1
    rw [cubicActionMatrix_map,hg0,cubicActionMatrix_one]
  have hd : A.det=1 := polynomialMatrix_det_one A B hAB hA0
  have hgt : g.map (eval t)=slChart (Finset.univ (α:=SLChartIndex 2)).toList
      (fun j=>t (cubicChartIndex j)) := by
    change (slChart _ (fun j=>X (cubicChartIndex j))).map (eval t)=_
    rw [slChart_map]
    simp only [eval_X]
  have he : (A.map (eval t)).det=1 := by
    change ((eval t).mapMatrix A).det=1
    rw [←(eval t).map_det,hd,map_one]
  change ((cubicActionMatrix g).map (eval t)).det=1 at he
  rw [cubicActionMatrix_map,hgt] at he
  exact he

end SelmerRank
