import SelmerRank.MatrixSLChartDerivative
import SelmerRank.HigherSectionKernel

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

def quadricMatrixTensor (a : Fin 20→R) : Fin 2→Matrix (Fin 4) (Fin 4) R :=
  fun i=>if i=0 then (quadricCoordinates a).1 else (quadricCoordinates a).2

theorem quadricMatrixTensor_map (a : Fin 20→R) (φ : R→+*S) (i : Fin 2) :
    quadricMatrixTensor (fun j=>φ (a j)) i = (quadricMatrixTensor a i).map φ := by
  unfold quadricMatrixTensor
  by_cases h : i=0 <;> simp [h,quadricCoordinates_map]

theorem quadricSLChart_eval₂ (φ : R→+*S) (a : Fin 20→R) (t : Fin 18→S) (i : Fin 20) :
    MvPolynomial.eval₂ φ t (quadricSLChart a i) =
      let j := quadricTorusIndex i
      matrixSpanPolynomial (quadricMatrixTensor (fun j=>φ (a j)))
        (slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j))))
        (slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j))))
        j.1 j.2.1 j.2.2 := by
  let ψ := MvPolynomial.eval₂Hom φ t
  let A := quadricMatrixTensor (fun j=>C (a j) : Fin 20→MvPolynomial (Fin 18) R)
  let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList
    (fun j=>X (quadricChartIndex (Sum.inl j)) : SLChartIndex 1→MvPolynomial (Fin 18) R)
  let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList
    (fun j=>X (quadricChartIndex (Sum.inr j)) : SLChartIndex 3→MvPolynomial (Fin 18) R)
  change ((matrixSpanPolynomial A g h (quadricTorusIndex i).1).map ψ)
    (quadricTorusIndex i).2.1 (quadricTorusIndex i).2.2=_
  rw [matrixSpanPolynomial_map]

  unfold g h
  rw [slChart_map,slChart_map]
  have ha : (fun j : Fin 2 => (A j).map ψ) = quadricMatrixTensor (fun j=>φ (a j)) := by
    funext j
    unfold A
    rw [←quadricMatrixTensor_map]
    congr 1
    funext k
    exact MvPolynomial.eval₂Hom_C _ _ _
  rw [ha]
  simp only [ψ,MvPolynomial.eval₂Hom_X']

theorem pfaffianSLChart_eval₂ (φ : R→+*S) (a : Fin 50→R) (t : Fin 48→S) (i : Fin 50) :
    MvPolynomial.eval₂ φ t (pfaffianSLChart a i) =
      let j := pfaffianTorusIndex i
      matrixSpanPolynomial (pfaffianCoordinateMatrices (fun j=>φ (a j)))
        (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j))))
        (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j))))
        j.1 j.2.1 j.2.2 := by
  let ψ := MvPolynomial.eval₂Hom φ t
  let A := pfaffianCoordinateMatrices (fun j=>C (a j) : Fin 50→MvPolynomial (Fin 48) R)
  let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList
    (fun j=>X (pfaffianChartIndex (Sum.inl j)) : SLChartIndex 4→MvPolynomial (Fin 48) R)
  let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList
    (fun j=>X (pfaffianChartIndex (Sum.inr j)) : SLChartIndex 4→MvPolynomial (Fin 48) R)
  change ((matrixSpanPolynomial A g h (pfaffianTorusIndex i).1).map ψ)
    (pfaffianTorusIndex i).2.1 (pfaffianTorusIndex i).2.2=_
  rw [matrixSpanPolynomial_map]

  unfold g h
  rw [slChart_map,slChart_map]
  have ha : (fun j : Fin 5 => (A j).map ψ) = pfaffianCoordinateMatrices (fun j=>φ (a j)) := by
    funext j
    unfold A
    rw [←pfaffianCoordinateMatrices_map]
    congr 1
    funext k
    exact MvPolynomial.eval₂Hom_C _ _ _
  rw [ha]
  simp only [ψ,MvPolynomial.eval₂Hom_X']

variable {m n : ℕ}

def chartSpanDirection (j : SLChartIndex m ⊕ SLChartIndex n) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Sum.elim slChartTangent (fun _=>0) j

def chartCongruenceDirection (j : SLChartIndex m ⊕ SLChartIndex n) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Sum.elim (fun _=>0) slChartTangent j

local notation "D" => TrivSqZeroExt R R

theorem dualChart_span (j : SLChartIndex m ⊕ SLChartIndex n) :
    slChart (Finset.univ (α:=SLChartIndex m)).toList
      (fun i=>if Sum.inl i=j then (TrivSqZeroExt.inr (1:R) : D) else 0) =
        dualMatrix 1 (chartSpanDirection j) := by
  cases j with
  | inl j => simpa [chartSpanDirection] using dualSLChart (R:=R) j
  | inr j => simp [chartSpanDirection,slChart_zero,dualMatrix_one]

theorem dualChart_congruence (j : SLChartIndex m ⊕ SLChartIndex n) :
    slChart (Finset.univ (α:=SLChartIndex n)).toList
      (fun i=>if Sum.inr i=j then (TrivSqZeroExt.inr (1:R) : D) else 0) =
        dualMatrix 1 (chartCongruenceDirection j) := by
  cases j with
  | inl j => simp [chartCongruenceDirection,slChart_zero,dualMatrix_one]
  | inr j => simpa [chartCongruenceDirection] using dualSLChart (R:=R) j

theorem quadricSLChart_derivative (a : Fin 20→R) (i : Fin 20) (j : SLChartIndex 1 ⊕ SLChartIndex 3) :
    eval (fun _=>0) (pderiv (quadricChartIndex j) (quadricSLChart a i)) =
      let p := quadricTorusIndex i
      matrixSpanTangent (quadricMatrixTensor a) (chartSpanDirection j) (chartCongruenceDirection j)
        p.1 p.2.1 p.2.2 := by
  have hd := (pderiv_zero_eq_dual (quadricSLChart a i) (quadricChartIndex j)).2
  rw [←hd,quadricSLChart_eval₂]
  simp only [Equiv.apply_eq_iff_eq]
  rw [dualChart_span,dualChart_congruence]
  have ha : quadricMatrixTensor (fun k=>TrivSqZeroExt.inlHom R R (a k)) =
      fun k=>dualMatrix (quadricMatrixTensor a k) 0 := by
    funext k
    rw [quadricMatrixTensor_map]
    rfl
  rw [ha]
  exact matrixSpan_dual _ _ _ _ _ _

theorem pfaffianSLChart_derivative (a : Fin 50→R) (i : Fin 50) (j : SLChartIndex 4 ⊕ SLChartIndex 4) :
    eval (fun _=>0) (pderiv (pfaffianChartIndex j) (pfaffianSLChart a i)) =
      let p := pfaffianTorusIndex i
      matrixSpanTangent (pfaffianCoordinateMatrices a) (chartSpanDirection j) (chartCongruenceDirection j)
        p.1 p.2.1 p.2.2 := by
  have hd := (pderiv_zero_eq_dual (pfaffianSLChart a i) (pfaffianChartIndex j)).2
  rw [←hd,pfaffianSLChart_eval₂]
  simp only [Equiv.apply_eq_iff_eq]
  rw [dualChart_span,dualChart_congruence]
  have ha : pfaffianCoordinateMatrices (fun k=>TrivSqZeroExt.inlHom R R (a k)) =
      fun k=>dualMatrix (pfaffianCoordinateMatrices a k) 0 := by
    funext k
    rw [pfaffianCoordinateMatrices_map]
    rfl
  rw [ha]
  exact matrixSpan_dual _ _ _ _ _ _

end SelmerRank
