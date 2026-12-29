import SelmerRank.QuadricSectionInvariants
import Mathlib.LinearAlgebra.Matrix.Adjugate

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

/-- Ring-polynomial matrix of the actual representation, with columns
obtained from the coordinate basis. -/
def quadricActionMatrix (g : Matrix (Fin 2) (Fin 2) R)
    (h : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 20) (Fin 20) R :=
  fun i j=>let p := quadricTorusIndex i
    matrixSpanPolynomial (quadricMatrixTensor (Pi.single j 1)) g h p.1 p.2.1 p.2.2

theorem quadricMatrixTensor_sum (a : Fin 20→R) :
    quadricMatrixTensor a = ∑ i, a i • quadricMatrixTensor (Pi.single i 1) := by
  funext m j k
  simp only [Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases m <;> fin_cases j <;> fin_cases k <;>
    simp [quadricMatrixTensor,quadricCoordinates,Pi.single_apply]

theorem quadricActionMatrix_mulVec (a : Fin 20→R)
    (g : Matrix (Fin 2) (Fin 2) R) (h : Matrix (Fin 4) (Fin 4) R) (i : Fin 20) :
    (quadricActionMatrix g h *ᵥ a) i =
      let p := quadricTorusIndex i
      matrixSpanPolynomial (quadricMatrixTensor a) g h p.1 p.2.1 p.2.2 := by
  let Q := fun j : Fin 20=>quadricMatrixTensor (Pi.single j (1:R))
  let p := quadricTorusIndex i
  have he : (∑ l,g l p.1 • (∑ j,a j • Q j l)) =
      ∑ j,a j • (∑ l,g l p.1 • Q j l) := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_comm]
  have ha : quadricMatrixTensor a=∑ j,a j • Q j := quadricMatrixTensor_sum a
  rw [ha]
  unfold matrixSpanPolynomial
  simp only [Finset.sum_apply,Pi.smul_apply]
  change (quadricActionMatrix g h *ᵥ a) i = (h.transpose*(∑ l,g l p.1 • (∑ j,a j • Q j l))*h) p.2.1 p.2.2
  rw [he,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    quadricActionMatrix,matrixSpanPolynomial,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem quadricActionMatrix_map {S : Type} [CommRing S] (φ : R→+*S)
    (g : Matrix (Fin 2) (Fin 2) R) (h : Matrix (Fin 4) (Fin 4) R) :
    (quadricActionMatrix g h).map φ=quadricActionMatrix (g.map φ) (h.map φ) := by
  ext i j
  change ((matrixSpanPolynomial (quadricMatrixTensor (Pi.single j 1)) g h (quadricTorusIndex i).1).map φ)
    (quadricTorusIndex i).2.1 (quadricTorusIndex i).2.2=_
  rw [matrixSpanPolynomial_map]
  have he : (fun i=>φ ((Pi.single j (1:R) : Fin 20→R) i))=Pi.single j 1 := by
    funext i
    by_cases h : i=j <;> simp [h]
  simp_rw [←quadricMatrixTensor_map,he]
  rfl

theorem quadricActionMatrix_field {k : Type} [Field k] (a : Fin 20→k)
    (g : Matrix (Fin 2) (Fin 2) k) (h : Matrix (Fin 4) (Fin 4) k) :
    quadricActionMatrix g h *ᵥ a=quadricVectorTransform a g h := by
  funext i
  rw [quadricActionMatrix_mulVec]
  rfl

theorem quadricActionMatrix_mul_field {k : Type} [Field k]
    (g g' : Matrix (Fin 2) (Fin 2) k) (h h' : Matrix (Fin 4) (Fin 4) k) :
    quadricActionMatrix g' h' * quadricActionMatrix g h=quadricActionMatrix (g*g') (h*h') := by
  ext i j
  have he (a : Fin 20→k) : (quadricActionMatrix g' h' * quadricActionMatrix g h) *ᵥ a=
      quadricActionMatrix (g*g') (h*h') *ᵥ a := by
    rw [←mulVec_mulVec,quadricActionMatrix_field,quadricActionMatrix_field,
      quadricVectorTransform_mul,quadricActionMatrix_field]
  have hd := congrFun (he (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct,Pi.single_apply,mul_ite,Finset.sum_ite_eq'] using hd

theorem quadricActionMatrix_one_field {k : Type} [Field k] :
    quadricActionMatrix (1 : Matrix (Fin 2) (Fin 2) k) 1=1 := by
  ext i j
  have he := congrFun (quadricActionMatrix_field (Pi.single j (1:k)) 1 1) i
  rw [quadricVectorTransform_one] at he
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,Finset.sum_ite_eq',Matrix.one_apply] using he

/-- Polynomial determinant of a chart matrix with a polynomial inverse.
Degree additivity makes the determinant constant; its value at zero
is one. -/
theorem polynomialMatrix_det_one {k ι σ : Type} [Field k] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι (MvPolynomial σ k))
    (hAB : A*B=1) (hA : A.map (eval 0)=1) : A.det=1 := by
  have he : A.det*B.det=1 := by rw [←det_mul,hAB,det_one]
  have ha : A.det≠0 := by intro h; rw [h,zero_mul] at he; exact zero_ne_one he
  have hb : B.det≠0 := by intro h; rw [h,mul_zero] at he; exact zero_ne_one he
  have hd := totalDegree_mul_of_isDomain ha hb
  rw [he,totalDegree_one] at hd
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show A.det.totalDegree=0 by omega)
  have h₀ : eval 0 A.det=1 := by
    rw [RingHom.map_det]
    change (A.map (eval 0)).det=1
    rw [hA,det_one]
  rw [hc,eval_C] at h₀
  rw [hc,h₀,map_one]

theorem quadricActionChart_det {k : Type} [Field k] (t : Fin 18→k) :
    (quadricActionMatrix
      (slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j))))
      (slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j))))).det=1 := by
  let R₀ := MvPolynomial (Fin 18) k
  let F := FractionRing R₀
  let φ : R₀→+*F := algebraMap R₀ F
  let g : Matrix (Fin 2) (Fin 2) R₀ := slChart (Finset.univ (α:=SLChartIndex 1)).toList
    (fun j=>X (quadricChartIndex (Sum.inl j)))
  let h : Matrix (Fin 4) (Fin 4) R₀ := slChart (Finset.univ (α:=SLChartIndex 3)).toList
    (fun j=>X (quadricChartIndex (Sum.inr j)))
  let A := quadricActionMatrix g h
  let B := quadricActionMatrix (adjugate g) (adjugate h)
  have hg : g.det=1 := slChart_det _ _
  have hh : h.det=1 := slChart_det _ _
  have hAB : A*B=1 := by
    apply Matrix.ext
    intro i j
    apply IsFractionRing.injective R₀ F
    change ((A*B).map φ) i j=(Matrix.map (1 : Matrix (Fin 20) (Fin 20) R₀) φ) i j
    rw [Matrix.map_mul,Matrix.map_one _ (map_zero φ) (map_one φ)]
    change ((quadricActionMatrix g h).map φ*(quadricActionMatrix (adjugate g) (adjugate h)).map φ) i j=_
    rw [quadricActionMatrix_map,quadricActionMatrix_map,quadricActionMatrix_mul_field,
      ←Matrix.map_mul,←Matrix.map_mul,adjugate_mul,adjugate_mul,hg,hh,one_smul,one_smul,
      Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.map_one _ (map_zero φ) (map_one φ),quadricActionMatrix_one_field]
  have hg0 : g.map (eval 0)=1 := by
    unfold g
    rw [slChart_map]
    have he : (fun j : SLChartIndex 1=>eval 0 (X (quadricChartIndex (Sum.inl j)) : R₀))=fun _=>0 := by
      funext j
      exact eval_X _
    rw [he,slChart_zero]
  have hh0 : h.map (eval 0)=1 := by
    unfold h
    rw [slChart_map]
    have he : (fun j : SLChartIndex 3=>eval 0 (X (quadricChartIndex (Sum.inr j)) : R₀))=fun _=>0 := by
      funext j
      exact eval_X _
    rw [he,slChart_zero]
  have hA : A.map (eval 0)=1 := by
    change (quadricActionMatrix g h).map (eval 0)=1
    rw [quadricActionMatrix_map,hg0,hh0,quadricActionMatrix_one_field]
  have hd := polynomialMatrix_det_one A B hAB hA
  have he := congrArg (eval t) hd
  rw [RingHom.map_det,map_one] at he
  change (A.map (eval t)).det=1 at he
  dsimp [A] at he
  rw [quadricActionMatrix_map] at he
  unfold g h at he
  rw [slChart_map,slChart_map] at he
  have ht₁ : (fun j : SLChartIndex 1=>eval t (X (quadricChartIndex (Sum.inl j)) : R₀))=
      fun j=>t (quadricChartIndex (Sum.inl j)) := funext fun _=>eval_X _
  have ht₂ : (fun j : SLChartIndex 3=>eval t (X (quadricChartIndex (Sum.inr j)) : R₀))=
      fun j=>t (quadricChartIndex (Sum.inr j)) := funext fun _=>eval_X _
  rw [ht₁,ht₂] at he
  exact he

end SelmerRank
