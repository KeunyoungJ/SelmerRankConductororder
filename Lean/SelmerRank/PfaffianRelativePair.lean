import SelmerRank.PfaffianChartLinear
import SelmerRank.HigherInvariantPairs
import SelmerRank.MordellWeightedRigidity

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

def pfaffianInvariantEval (p : MvPolynomial (Fin 50) ℤ) (x : Fin 50→R) : R :=
  MvPolynomial.eval x (p.map (Int.castRingHom R))

theorem pfaffianInvariantEval_map (p : MvPolynomial (Fin 50) ℤ) (φ : R→+*S) (x : Fin 50→R) :
    φ (pfaffianInvariantEval p x)=pfaffianInvariantEval p (fun i=>φ (x i)) := by
  unfold pfaffianInvariantEval
  rw [←MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id,
    MvPolynomial.eval₂_eq_eval_map,MvPolynomial.map_map,
    show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

theorem pfaffianInvariantEval_relation (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ)
    (he : c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial)
    (x : Fin 50→R) :
    (pfaffianInvariantEval c4 x)^3-(pfaffianInvariantEval c6 x)^2=
      (54*(s:R))*pfaffianDiscriminant x := by
  let ψ := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have hh := congrArg ψ he
  rw [map_sub,map_pow,map_pow,map_mul,MvPolynomial.eval₂Hom_C] at hh
  change ψ c4^3-ψ c6^2=Int.castRingHom R (54*s)*ψ pfaffianDiscriminantPolynomial at hh
  rw [map_mul,map_ofNat] at hh
  unfold pfaffianInvariantEval
  simp only [←MvPolynomial.eval₂_eq_eval_map]
  change ψ c4^3-ψ c6^2=(54*(s:R))*pfaffianDiscriminant x
  have hD : ψ pfaffianDiscriminantPolynomial=pfaffianDiscriminant x := by
    change MvPolynomial.eval₂ (Int.castRingHom R) x pfaffianDiscriminantPolynomial=_
    rw [MvPolynomial.eval₂_eq_eval_map,pfaffianDiscriminantPolynomial_eval]
  rw [hD] at hh
  exact hh

theorem pfaffianActionMatrix_charZero_relative {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    (hInv : FisherPfaffianRelativeInvariantInput) (a : Fin 50→T)
    (g h : Matrix (Fin 5) (Fin 5) T) (hg : g.det≠0) (hh : h.det≠0) :
    pfaffianDiscriminant (pfaffianActionMatrix g h *ᵥ a)=
      (g.det*h.det^2)^12*pfaffianDiscriminant a := by
  let F := FractionRing T
  let φ : T→+*F := algebraMap T F
  apply IsFractionRing.injective T F
  rw [pfaffianDiscriminant_map,map_mul,map_pow,map_mul,map_pow,pfaffianDiscriminant_map]
  have hmap : (fun i=>φ ((pfaffianActionMatrix g h *ᵥ a) i)) =
      pfaffianVectorTransform (fun i=>φ (a i)) (g.map φ) (h.map φ) := by
    rw [←pfaffianActionMatrix_field]
    funext i
    rw [φ.map_mulVec,pfaffianActionMatrix_map]
    rfl
  rw [hmap]
  have hg' : (g.map φ).det≠0 := by
    change (φ.mapMatrix g).det≠0
    rw [←φ.map_det]
    exact fun hz=>hg ((IsFractionRing.injective T F) (hz.trans (map_zero φ).symm))
  have hh' : (h.map φ).det≠0 := by
    change (φ.mapMatrix h).det≠0
    rw [←φ.map_det]
    exact fun hz=>hh ((IsFractionRing.injective T F) (hz.trans (map_zero φ).symm))
  have he := hInv F (fun i=>φ (a i)) (g.map φ) (h.map φ) hg' hh'
  change _ = ((φ.mapMatrix g).det*(φ.mapMatrix h).det^2)^12*_ at he
  rw [←φ.map_det,←φ.map_det] at he
  exact he

end SelmerRank
