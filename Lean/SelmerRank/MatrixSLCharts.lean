import SelmerRank.SpecialLinearChart
import SelmerRank.RepresentationMatrixSpan
import SelmerRank.LocalMatrixGL

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators NumberField

namespace SelmerRank
variable {R : Type} [CommRing R]

/-- Ring-polynomial form of the span/congruence action. -/
def matrixSpanPolynomial {m n : ℕ} (A : Fin m→Matrix (Fin n) (Fin n) R)
    (g : Matrix (Fin m) (Fin m) R) (h : Matrix (Fin n) (Fin n) R) (i : Fin m) :
    Matrix (Fin n) (Fin n) R :=
  h.transpose*(∑ j,g j i • A j)*h

theorem matrixSpanPolynomial_map {S : Type} [CommRing S] (φ : R→+*S)
    {m n : ℕ} (A : Fin m→Matrix (Fin n) (Fin n) R)
    (g : Matrix (Fin m) (Fin m) R) (h : Matrix (Fin n) (Fin n) R) (i : Fin m) :
    (matrixSpanPolynomial A g h i).map φ =
      matrixSpanPolynomial (fun j=>(A j).map φ) (g.map φ) (h.map φ) i := by
  ext u v
  simp [matrixSpanPolynomial,Matrix.mul_apply,Matrix.smul_apply,Matrix.sum_apply,map_sum,map_mul]

def quadricChartIndex : SLChartIndex 1 ⊕ SLChartIndex 3 ≃ Fin 18 :=
  Fintype.equivFinOfCardEq (by decide)

def pfaffianChartIndex : SLChartIndex 4 ⊕ SLChartIndex 4 ≃ Fin 48 :=
  Fintype.equivFinOfCardEq (by decide)

def quadricSLChart (a : Fin 20→R) (i : Fin 20) : MvPolynomial (Fin 18) R :=
  let b := fun j=>C (a j)
  let A : Fin 2→Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 18) R) :=
    fun k=>if k=0 then (quadricCoordinates b).1 else (quadricCoordinates b).2
  let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>X (quadricChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>X (quadricChartIndex (Sum.inr j)))
  let j := quadricTorusIndex i
  matrixSpanPolynomial A g h j.1 j.2.1 j.2.2

def pfaffianSLChart (a : Fin 50→R) (i : Fin 50) : MvPolynomial (Fin 48) R :=
  let A := pfaffianCoordinateMatrices (fun j=>C (a j))
  let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>X (pfaffianChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>X (pfaffianChartIndex (Sum.inr j)))
  let j := pfaffianTorusIndex i
  matrixSpanPolynomial A g h j.1 j.2.1 j.2.2

theorem quadricSLChart_action {k : Type} [Field k] (φ : R→+*k) (a : Fin 20→R)
    (t : Fin 18→k) (i : Fin 20) :
    eval t (map φ (quadricSLChart a i)) =
      quadricVectorTransform (fun j=>φ (a j))
        (slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j))))
        (slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j)))) i := by
  let ψ := MvPolynomial.eval₂Hom φ t
  let A : Fin 2→Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 18) R) :=
    fun j=>if j=0 then (quadricCoordinates (fun j=>C (a j))).1 else (quadricCoordinates (fun j=>C (a j))).2
  let g : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 18) R) :=
    slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>X (quadricChartIndex (Sum.inl j)))
  let h : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 18) R) :=
    slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>X (quadricChartIndex (Sum.inr j)))
  rw [eval_map]
  change ((matrixSpanPolynomial A g h (quadricTorusIndex i).1).map ψ)
    (quadricTorusIndex i).2.1 (quadricTorusIndex i).2.2=_
  rw [matrixSpanPolynomial_map]
  unfold g h
  rw [slChart_map,slChart_map]
  have ha : (fun j : Fin 2=>(if j=0 then (quadricCoordinates (fun j=>C (a j))).1
      else (quadricCoordinates (fun j=>C (a j))).2).map ψ) =
      quadricTensor (fun j=>φ (a j)) := by
    funext j
    simp only [quadricTensor]
    have h := quadricCoordinates_map (fun j=>C (a j)) ψ
    by_cases hj : j=0
    · simp only [hj,ite_true]
      simpa [ψ] using (congrArg Prod.fst h).symm
    · simp only [hj,ite_false]
      simpa [ψ] using (congrArg Prod.snd h).symm
  change matrixSpanPolynomial (fun j=>(A j).map ψ) _ _ _ _ _=_
  unfold A
  rw [ha]
  simp [ψ,quadricVectorTransform,quadricTensorCoefficients,matrixSpanPolynomial,matrixSpanTransform]

theorem pfaffianSLChart_action {k : Type} [Field k] (φ : R→+*k) (a : Fin 50→R)
    (t : Fin 48→k) (i : Fin 50) :
    eval t (map φ (pfaffianSLChart a i)) =
      pfaffianVectorTransform (fun j=>φ (a j))
        (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j))))
        (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))) i := by
  let ψ := MvPolynomial.eval₂Hom φ t
  let A := pfaffianCoordinateMatrices (fun j=>C (a j) : Fin 50→MvPolynomial (Fin 48) R)
  let g : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 48) R) :=
    slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>X (pfaffianChartIndex (Sum.inl j)))
  let h : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 48) R) :=
    slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>X (pfaffianChartIndex (Sum.inr j)))
  rw [eval_map]
  change ((matrixSpanPolynomial A g h (pfaffianTorusIndex i).1).map ψ)
    (pfaffianTorusIndex i).2.1 (pfaffianTorusIndex i).2.2=_
  rw [matrixSpanPolynomial_map]
  unfold g h
  rw [slChart_map,slChart_map]
  unfold A
  have ha : (fun j : Fin 5=>(pfaffianCoordinateMatrices (fun j=>C (a j)) j).map ψ) =
      pfaffianCoordinateMatrices (fun j=>φ (a j)) := by
    funext j
    rw [←pfaffianCoordinateMatrices_map]
    simp [ψ]
  rw [ha]
  simp [ψ,pfaffianVectorTransform,pfaffianTensorCoefficients,matrixSpanPolynomial,matrixSpanTransform]

variable {K : Type} [Field K] [NumberField K]

/-- Every integral parameter gives an actual local GL element;
this applies to both factors of the level-four and five charts. -/
theorem slChart_localGL (v : FinitePrime K) {s : ℕ}
    (L : List (SLChartIndex s)) (t : SLChartIndex s→LocalIntegers v) :
    localGL v (slChart L (fun i=>(LocalIntegers v).subtype (t i))) := by
  rw [←slChart_map]
  exact localGL_of_integral v _ (by rw [slChart_det]; exact isUnit_one)

end SelmerRank
