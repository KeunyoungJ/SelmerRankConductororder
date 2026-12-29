import SelmerRank.PfaffianInvariantTangent

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem pfaffianTangentMatrix_map (φ : R→+*S) (a : Fin 50→R) :
    (pfaffianTangentMatrix a).map φ=pfaffianTangentMatrix (fun j=>φ (a j)) := by
  apply Matrix.ext
  intro i j
  change φ (eval 0 (pderiv j (pfaffianSLChart a i)))=
    eval 0 (pderiv j (pfaffianSLChart (fun j=>φ (a j)) i))
  rw [MvPolynomial.map_eval,←pderiv_map,pfaffianSLChart_coeff_map]
  rw [show (⇑φ ∘ (0:Fin 48→R))=(0:Fin 48→S) from funext fun _=>map_zero φ]

theorem pfaffianSLChart_linear (a : Fin 50→R) (i : Fin 50) :
    pfaffianSLChart a i=∑ j,C (a j)*pfaffianSLChart (Pi.single j 1) i := by
  let P := MvPolynomial (Fin 48) R
  let g : Matrix (Fin 5) (Fin 5) P := slChart (Finset.univ (α:=SLChartIndex 4)).toList
    (fun j=>X (pfaffianChartIndex (Sum.inl j)))
  let h : Matrix (Fin 5) (Fin 5) P := slChart (Finset.univ (α:=SLChartIndex 4)).toList
    (fun j=>X (pfaffianChartIndex (Sum.inr j)))
  let L := pfaffianActionMatrix g h
  have he (a : Fin 50→R) : pfaffianSLChart a i=(L *ᵥ fun j=>C (a j)) i := by
    rw [pfaffianActionMatrix_mulVec]
    rfl
  rw [he]
  simp_rw [he]
  have hb (j : Fin 50) : (fun l=>C ((Pi.single j 1 : Fin 50→R) l))=(Pi.single j 1 : Fin 50→P) := by
    funext l
    by_cases hl : l=j <;> simp [hl]
  simp_rw [hb,mulVec_single_one]
  change (∑ j,L i j*C (a j))=_
  exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)

theorem pfaffianTangentMatrix_linear (a : Fin 50→R) (i : Fin 50) (j : Fin 48) :
    pfaffianTangentMatrix a i j=∑ l,a l*pfaffianTangentMatrix (Pi.single l 1) i j := by
  change eval 0 (pderiv j (pfaffianSLChart a i))=_
  rw [pfaffianSLChart_linear,map_sum,map_sum]
  simp [pfaffianTangentMatrix]

/-- The chart tangent is linear in the fifty representation
coordinates, also after replacing the coordinates by polynomials. -/
theorem pfaffianTangentMatrix_degree {k σ : Type} [Field k]
    (a : Fin 50→MvPolynomial σ k) (d : ℕ) (ha : ∀ i,(a i).totalDegree≤d)
    (i : Fin 50) (j : Fin 48) :
    (pfaffianTangentMatrix a i j).totalDegree≤d := by
  rw [pfaffianTangentMatrix_linear]
  apply totalDegree_finsetSum_le
  intro l _
  have he : (fun r=>C ((Pi.single l 1 : Fin 50→k) r))=
      (Pi.single l 1 : Fin 50→MvPolynomial σ k) := by
    funext r
    by_cases hr : r=l <;> simp [hr]
  have ht := pfaffianTangentMatrix_map (MvPolynomial.C : k→+*MvPolynomial σ k)
    (Pi.single l 1)
  rw [he] at ht
  have ht' : C (pfaffianTangentMatrix (Pi.single l (1:k)) i j)=
      pfaffianTangentMatrix (Pi.single l 1 : Fin 50→MvPolynomial σ k) i j :=
    congrFun (congrFun ht i) j
  rw [←ht']
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact ha l

end SelmerRank
