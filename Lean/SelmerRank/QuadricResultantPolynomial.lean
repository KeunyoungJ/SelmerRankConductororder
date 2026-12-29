import SelmerRank.QuadricResultantNonzero
import SelmerRank.QuadricCoordinateSlice
import SelmerRank.MvPolynomialAffineLine
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank

def quadricLineResultant {R : Type} [CommRing R] (x : Fin 20 → R) : R :=
  let P := quadricDiscriminantLine x
  (polynomialSylvester 24 23 P P.derivative).det

theorem quadricLineResultant_map {R S : Type} [CommRing R] [CommRing S]
    (x : Fin 20 → R) (φ : R →+* S) :
    φ (quadricLineResultant x)=quadricLineResultant (fun i=>φ (x i)) := by
  unfold quadricLineResultant
  rw [φ.map_det]
  change ((polynomialSylvester 24 23 (quadricDiscriminantLine x) (quadricDiscriminantLine x).derivative).map φ).det=_
  rw [polynomialSylvester_map,← Polynomial.derivative_map,quadricDiscriminantLine_map]

/-- A single integral polynomial in the nineteen transverse coordinates
detects every line on which the discriminant has a multiple root. -/
def quadricResultantPolynomial : MvPolynomial (Fin 19) ℤ :=
  quadricLineResultant (Fin.cons 0 MvPolynomial.X)

theorem quadricResultantPolynomial_eval {R : Type} [CommRing R] (y : Fin 19 → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) y quadricResultantPolynomial =
      quadricLineResultant (Fin.cons 0 y) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) y
  change φ (quadricResultantPolynomial) = _
  rw [quadricResultantPolynomial,quadricLineResultant_map]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => exact map_zero φ
  | succ i => exact MvPolynomial.eval₂Hom_X' _ _ _

theorem quadricResultantPolynomial_witness :
    MvPolynomial.eval (fun i : Fin 19=>quadricSquarefreeBase ℤ i.succ) quadricResultantPolynomial =
      quadricSquarefreeIntegerResultant := by
  rw [← MvPolynomial.eval₂_id]
  have hφ : (RingHom.id ℤ) = Int.castRingHom ℤ := Subsingleton.elim _ _
  rw [hφ,quadricResultantPolynomial_eval]
  change quadricLineResultant _=quadricLineResultant (quadricSquarefreeBase ℤ)
  have he : Fin.cons 0 (fun i : Fin 19=>quadricSquarefreeBase ℤ i.succ)=quadricSquarefreeBase ℤ := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [he]

theorem quadricResultantPolynomial_map_ne_zero {F : Type} [Field F]
    (h : (quadricSquarefreeIntegerResultant:F)≠0) :
    MvPolynomial.map (Int.castRingHom F) quadricResultantPolynomial≠0 := by
  intro hz
  have he := congrArg (MvPolynomial.eval (fun i : Fin 19=>(quadricSquarefreeBase ℤ i.succ:F))) hz
  rw [MvPolynomial.eval_map,map_zero] at he
  have hw := congrArg (Int.castRingHom F) quadricResultantPolynomial_witness
  have hw' : (Int.castRingHom F) (MvPolynomial.eval (fun i : Fin 19=>quadricSquarefreeBase ℤ i.succ)
      quadricResultantPolynomial)=
      MvPolynomial.eval₂ (Int.castRingHom F) (fun i : Fin 19=>(quadricSquarefreeBase ℤ i.succ:F))
      quadricResultantPolynomial := by
    rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂]
    simp
  rw [hw',he] at hw
  exact h hw.symm

theorem quadricDiscriminantLine_derivative_eval {R : Type} [CommRing R] (x : Fin 20 → R) (t : R) :
    (quadricDiscriminantLine x).derivative.eval t=
      ∑ i, quadricDiscriminantDirection R i*
        quadricGradient i (fun j=>quadricDiscriminantDirection R j*t+x j) := by
  have he : mvPolynomialAffineLine (quadricDiscriminantDirection R) x (quadricDiscriminantPolynomial R) =
      quadricDiscriminantLine x := by
    rw [quadricDiscriminantPolynomial,quadricDiscriminant_map,quadricDiscriminantLine]
    congr 1
    funext i
    simp [mvPolynomialAffineLine]
  rw [← he,mvPolynomialAffineLine_derivative_eval]
  rfl

end SelmerRank
