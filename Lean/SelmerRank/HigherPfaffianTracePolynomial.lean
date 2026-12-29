import SelmerRank.HigherPfaffianTraceSpan
import SelmerRank.PfaffianPairWeights

/-! The trace powers are integral polynomials. The field identity passes to characteristic-zero domains via their fraction fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

open MvPolynomial

def tracePolynomial (d : ℕ) : MvPolynomial (Fin 50) ℤ :=
  Matrix.trace (traceMatrix (fun i => X i) ^ d)

theorem trace_matrix_map {R T : Type} [CommRing R] [CommRing T]
    (φ : R →+* T) (x : Fin 50 → R) :
    (traceMatrix x).map φ = traceMatrix (fun i => φ (x i)) := by
  ext ⟨i,r⟩ ⟨s,j⟩
  simp only [Matrix.map_apply,traceMatrix,of_apply,traceContract,traceHessian,traceOrdered,
    traceSign,traceDelta,map_sum,map_mul,map_add,map_intCast,pfaffianCoordinateMatrices_map,
    pfaffianDerivativeCoefficient_map,apply_ite,map_one,map_zero]

theorem trace_power_map {R T : Type} [CommRing R] [CommRing T]
    (φ : R →+* T) (x : Fin 50 → R) (d : ℕ) :
    φ (Matrix.trace (traceMatrix x ^ d)) = Matrix.trace (traceMatrix (fun i => φ (x i)) ^ d) := by
  have h : φ.mapMatrix (traceMatrix x ^ d) = traceMatrix (fun i => φ (x i)) ^ d := by
    rw [map_pow,RingHom.mapMatrix_apply,trace_matrix_map]
  rw [←h,RingHom.mapMatrix_apply]
  simp only [Matrix.trace,diag_apply,map_sum,Matrix.map_apply]

theorem trace_polynomial_eval {R : Type} [CommRing R] (x : Fin 50 → R) (d : ℕ) :
    pfaffianInvariantEval (tracePolynomial d) x = Matrix.trace (traceMatrix x ^ d) := by
  unfold pfaffianInvariantEval tracePolynomial
  rw [←MvPolynomial.eval₂_eq_eval_map]
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) x) _ = _
  rw [trace_power_map]
  simp only [MvPolynomial.eval₂Hom_X']


theorem trace_action_domain {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    (x : Fin 50 → T) (g h : Matrix (Fin 5) (Fin 5) T) (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (d : ℕ) (hd : 0 < d) :
    pfaffianInvariantEval (tracePolynomial d) (pfaffianActionMatrix g h *ᵥ x) =
      (g.det * h.det^2)^d * pfaffianInvariantEval (tracePolynomial d) x := by
  let L := FractionRing T
  let φ := algebraMap T L
  apply IsFractionRing.injective T L
  rw [pfaffianInvariantEval_map,map_mul,map_pow,map_mul,map_pow,pfaffianInvariantEval_map]
  have hmap : (fun i => φ ((pfaffianActionMatrix g h *ᵥ x) i)) =
      pfaffianVectorTransform (fun i => φ (x i)) (g.map φ) (h.map φ) := by
    rw [←pfaffianActionMatrix_field]
    funext i
    rw [φ.map_mulVec,pfaffianActionMatrix_map]
    rfl
  have hn (A : Matrix (Fin 5) (Fin 5) T) (ha : A.det ≠ 0) : (A.map φ).det ≠ 0 := by
    change (φ.mapMatrix A).det ≠ 0
    rw [←φ.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective T L)).mpr ha
  rw [hmap,trace_polynomial_eval,trace_polynomial_eval,trace_power_relative _ _ _ (hn g hg) (hn h hh) d hd]
  rw [φ.map_det,φ.map_det]
  rfl

end SelmerRank.HigherRecord
