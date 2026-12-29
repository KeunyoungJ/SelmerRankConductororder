import SelmerRank.QuadricSquarefreeBezout
import SelmerRank.QuadricDiscriminantLineMap

set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical

namespace SelmerRank

def quadricSquarefreeIntegerResultant : ℤ :=
  let P := quadricDiscriminantLine (quadricSquarefreeBase ℤ)
  (polynomialSylvester 24 23 P P.derivative).det

theorem quadricSquarefreeIntegerResultant_ne_zero : quadricSquarefreeIntegerResultant≠0 := by
  let : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  let φ := Int.castRingHom (ZMod 101)
  let P := quadricDiscriminantLine (quadricSquarefreeBase ℤ)
  let p := P.map φ
  have hcop : IsCoprime p p.derivative := by
    refine ⟨quadricSquarefreeBezoutU.map φ,quadricSquarefreeBezoutV.map φ,?_⟩
    have h := congrArg (Polynomial.mapRingHom φ) quadricSquarefreeBezout_identity
    change Polynomial.mapRingHom φ (quadricSquarefreeBezoutU*P+quadricSquarefreeBezoutV*P.derivative)=_ at h
    rw [map_add,map_mul,map_mul] at h
    change quadricSquarefreeBezoutU.map φ*p+quadricSquarefreeBezoutV.map φ*P.derivative.map φ = _ at h
    rw [← Polynomial.derivative_map] at h
    rw [h]
    rw [map_add,map_mul,map_one,map_ofNat]
    have he : (101 : (ZMod 101)[X])=0 := by
      rw [← Polynomial.C_ofNat]
      exact Polynomial.C_eq_zero.mpr (by decide)
    rw [he,zero_mul,add_zero]
  have hp : p.natDegree=24 ∧ p.leadingCoeff=65229815808 := by
    dsimp only [p,P]
    rw [quadricDiscriminantLine_map]
    exact quadricDiscriminantLine_degree_leading_of_good _ (by decide)
  have hq : p.derivative.natDegree=23 := by
    have hh : p.derivative.coeff 23≠0 := by
      rw [Polynomial.coeff_derivative,show 23+1=24 by decide,← hp.1,coeff_natDegree,hp.2]
      decide
    exact le_antisymm ((Polynomial.natDegree_derivative_le p).trans_eq (by rw [hp.1])) (le_natDegree_of_ne_zero hh)
  have hd := polynomialSylvester_det_ne_zero_of_isCoprime 24 23 (by decide) (by decide) p p.derivative hp.1 hq hcop
  intro h
  have he := congrArg φ h
  change φ ((polynomialSylvester 24 23 P P.derivative).det)=φ 0 at he
  rw [φ.map_det] at he
  change ((polynomialSylvester 24 23 P P.derivative).map φ).det=φ 0 at he
  rw [polynomialSylvester_map,← Polynomial.derivative_map,φ.map_zero] at he
  exact hd he

end SelmerRank
