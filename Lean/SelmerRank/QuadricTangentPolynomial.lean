import SelmerRank.QuadricInvariantTangent

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem quadricTangentMatrix_map (φ : R→+*S) (a : Fin 20→R) :
    (quadricTangentMatrix a).map φ=quadricTangentMatrix (fun j=>φ (a j)) := by
  apply Matrix.ext
  intro i j
  change φ (eval 0 (pderiv j (quadricSLChart a i)))=
    eval 0 (pderiv j (quadricSLChart (fun j=>φ (a j)) i))
  rw [MvPolynomial.map_eval,←pderiv_map,quadricSLChart_coeff_map]
  rw [show (⇑φ ∘ (0:Fin 18→R))=(0:Fin 18→S) from funext fun _=>map_zero φ]

theorem quadricSLChart_linear (a : Fin 20→R) (i : Fin 20) :
    quadricSLChart a i=∑ j,C (a j)*quadricSLChart (Pi.single j 1) i := by
  let P := MvPolynomial (Fin 18) R
  let g : Matrix (Fin 2) (Fin 2) P := slChart (Finset.univ (α:=SLChartIndex 1)).toList
    (fun j=>X (quadricChartIndex (Sum.inl j)))
  let h : Matrix (Fin 4) (Fin 4) P := slChart (Finset.univ (α:=SLChartIndex 3)).toList
    (fun j=>X (quadricChartIndex (Sum.inr j)))
  let L := quadricActionMatrix g h
  have he (a : Fin 20→R) : quadricSLChart a i=(L *ᵥ fun j=>C (a j)) i := by
    rw [quadricActionMatrix_mulVec]
    rfl
  rw [he]
  simp_rw [he]
  have hb (j : Fin 20) : (fun l=>C ((Pi.single j 1 : Fin 20→R) l))=(Pi.single j 1 : Fin 20→P) := by
    funext l
    by_cases hl : l=j <;> simp [hl]
  simp_rw [hb,mulVec_single_one]
  change (∑ j,L i j*C (a j))=_
  exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)

theorem quadricTangentMatrix_linear (a : Fin 20→R) (i : Fin 20) (j : Fin 18) :
    quadricTangentMatrix a i j=∑ l,a l*quadricTangentMatrix (Pi.single l 1) i j := by
  change eval 0 (pderiv j (quadricSLChart a i))=_
  rw [quadricSLChart_linear,map_sum,map_sum]
  simp [quadricTangentMatrix]

/-- The chart tangent is linear in the twenty representation
coordinates, also after replacing the coordinates by polynomials. -/
theorem quadricTangentMatrix_degree {k σ : Type} [Field k]
    (a : Fin 20→MvPolynomial σ k) (d : ℕ) (ha : ∀ i,(a i).totalDegree≤d)
    (i : Fin 20) (j : Fin 18) :
    (quadricTangentMatrix a i j).totalDegree≤d := by
  rw [quadricTangentMatrix_linear]
  apply totalDegree_finsetSum_le
  intro l _
  have he : (fun r=>C ((Pi.single l 1 : Fin 20→k) r))=
      (Pi.single l 1 : Fin 20→MvPolynomial σ k) := by
    funext r
    by_cases hr : r=l <;> simp [hr]
  have ht := quadricTangentMatrix_map (MvPolynomial.C : k→+*MvPolynomial σ k)
    (Pi.single l 1)
  rw [he] at ht
  have ht' : C (quadricTangentMatrix (Pi.single l (1:k)) i j)=
      quadricTangentMatrix (Pi.single l 1 : Fin 20→MvPolynomial σ k) i j :=
    congrFun (congrFun ht i) j
  rw [←ht']
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact ha l

end SelmerRank
