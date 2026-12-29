import SelmerRank.CubicInvariantTangent

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem cubicTangentMatrix_map (φ : R→+*S) (a : Fin 10→R) :
    (cubicTangentMatrix a).map φ=cubicTangentMatrix (fun j=>φ (a j)) := by
  apply Matrix.ext
  intro i j
  change φ (eval 0 (pderiv j (cubicSLChart a i)))=
    eval 0 (pderiv j (cubicSLChart (fun j=>φ (a j)) i))
  rw [MvPolynomial.map_eval,←pderiv_map,cubicSLChart_coeff_map]
  rw [show (⇑φ ∘ (0:Fin 8→R))=(0:Fin 8→S) from funext fun _=>map_zero φ]

theorem cubicSLChart_linear (a : Fin 10→R) (i : Fin 10) :
    cubicSLChart a i=∑ j,C (a j)*cubicSLChart (Pi.single j 1) i := by
  let P := MvPolynomial (Fin 8) R
  let g : Matrix (Fin 3) (Fin 3) P := cubicSLMatrix
  let L := cubicActionMatrix g
  have he (a : Fin 10→R) : cubicSLChart a i=(L *ᵥ fun j=>C (a j)) i := by
    rw [cubicActionMatrix_mulVec]
    rfl
  rw [he]
  simp_rw [he]
  have hb (j : Fin 10) : (fun l=>C ((Pi.single j 1 : Fin 10→R) l))=(Pi.single j 1 : Fin 10→P) := by
    funext l
    by_cases hl : l=j <;> simp [hl]
  simp_rw [hb,mulVec_single_one]
  change (∑ j,L i j*C (a j))=_
  exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)

theorem cubicTangentMatrix_linear (a : Fin 10→R) (i : Fin 10) (j : Fin 8) :
    cubicTangentMatrix a i j=∑ l,a l*cubicTangentMatrix (Pi.single l 1) i j := by
  change eval 0 (pderiv j (cubicSLChart a i))=_
  rw [cubicSLChart_linear,map_sum,map_sum]
  simp [cubicTangentMatrix]

/-- The chart tangent is linear in the ten representation
coordinates, also after replacing the coordinates by polynomials. -/
theorem cubicTangentMatrix_degree {k σ : Type} [Field k]
    (a : Fin 10→MvPolynomial σ k) (d : ℕ) (ha : ∀ i,(a i).totalDegree≤d)
    (i : Fin 10) (j : Fin 8) :
    (cubicTangentMatrix a i j).totalDegree≤d := by
  rw [cubicTangentMatrix_linear]
  apply totalDegree_finsetSum_le
  intro l _
  have he : (fun r=>C ((Pi.single l 1 : Fin 10→k) r))=
      (Pi.single l 1 : Fin 10→MvPolynomial σ k) := by
    funext r
    by_cases hr : r=l <;> simp [hr]
  have ht := cubicTangentMatrix_map (MvPolynomial.C : k→+*MvPolynomial σ k)
    (Pi.single l 1)
  rw [he] at ht
  have ht' : C (cubicTangentMatrix (Pi.single l (1:k)) i j)=
      cubicTangentMatrix (Pi.single l 1 : Fin 10→MvPolynomial σ k) i j :=
    congrFun (congrFun ht i) j
  rw [←ht']
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact ha l

end SelmerRank
