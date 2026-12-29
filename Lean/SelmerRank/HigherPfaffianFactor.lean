import SelmerRank.PfaffianPairInvariant
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! A single monomial specialization of a product over an integral
domain forces each factor to be a monomial in the same parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherSiegel
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R]

theorem factor_line {p q : R[X]} {a : R} {n : ℕ} (ha : a ≠ 0) (h : p*q = C a * X^n) :
    p.natDegree + q.natDegree = n ∧
      p = C (p.eval 1) * X^p.natDegree := by
  have hpq : p*q ≠ 0 := by rw [h]; exact mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)
  have hp := left_ne_zero_of_mul hpq
  have hq := right_ne_zero_of_mul hpq
  have hd := congrArg natDegree h
  rw [natDegree_mul hp hq,natDegree_C_mul_X_pow _ _ ha] at hd
  have ht := congrArg natTrailingDegree h
  rw [natTrailingDegree_mul hp hq,natTrailingDegree_mul_X_pow (C_ne_zero.mpr ha),
    natTrailingDegree_C,zero_add] at ht
  have he : p.natDegree = p.natTrailingDegree := by
    have h₁ := p.natTrailingDegree_le_natDegree
    have h₂ := q.natTrailingDegree_le_natDegree
    omega
  refine ⟨hd,?_⟩
  have hm : p = C (p.coeff p.natDegree) * X ^ p.natDegree := by
    ext i
    rw [coeff_C_mul,coeff_X_pow]
    rcases lt_trichotomy i p.natDegree with hi|hi|hi
    · rw [ite_eq_right hi.ne,mul_zero,coeff_eq_zero_of_lt_natTrailingDegree (he ▸ hi)]
    · rw [hi,ite_eq_left rfl,mul_one]
    · rw [ite_eq_right hi.ne',mul_zero,coeff_eq_zero_of_natDegree_lt hi]
  have hx := congrArg (eval (1:R)) hm
  rw [eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at hx
  rw [hx]
  exact hm

theorem factor_constant {p q : R[X]} {a : R} (ha : a ≠ 0) (h : p*q = C a) (t : R) :
    p.eval t = p.eval 0 := by
  obtain ⟨hd,he⟩ := factor_line (n:=0) ha (by simpa using h)
  have hp : p.natDegree = 0 := by omega
  rw [hp,pow_zero,mul_one] at he
  rw [he,eval_C,eval_C]


abbrev FactorPoly := MvPolynomial (Fin 50) ℚ

def pathEval [Algebra ℚ R] (p : FactorPoly) (x : Fin 50 → R) : R :=
  MvPolynomial.eval₂ (algebraMap ℚ R) x p

omit [IsDomain R] in
theorem path_eval_map [Algebra ℚ R] {S : Type} [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (p : FactorPoly) (x : Fin 50 → R) :
    φ (pathEval p x) = pathEval p (φ ∘ x) := by
  unfold pathEval
  rw [MvPolynomial.hom_eval₂,show φ.comp (algebraMap ℚ R) = algebraMap ℚ S from Subsingleton.elim _ _]
  rfl

omit [IsDomain R] in
theorem path_eval_disc [Algebra ℚ R] (x : Fin 50 → R) :
    pathEval (MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial) x =
      pfaffianDiscriminant x := by
  unfold pathEval
  rw [MvPolynomial.eval₂_eq_eval_map,MvPolynomial.map_map,
    show (algebraMap ℚ R).comp (Int.castRingHom ℚ) = Int.castRingHom R from Subsingleton.elim _ _]
  exact pfaffianDiscriminantPolynomial_eval _

theorem path_factor [Algebra ℚ R] {p q : FactorPoly}
    (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (x : Fin 50 → R[X]) {a : R} {n : ℕ} (ha : a ≠ 0)
    (hd : pfaffianDiscriminant x = C a * X^n) :
    (pathEval p x).natDegree + (pathEval q x).natDegree = n ∧ ∀ t : R,
      pathEval p (fun i => (x i).eval t) = pathEval p (fun i => (x i).eval 1) * t^(pathEval p x).natDegree := by
  have he : pathEval p x * pathEval q x = C a * X^n := by
    rw [← hd,← path_eval_disc x,← h]
    exact (map_mul (MvPolynomial.eval₂Hom (algebraMap ℚ R[X]) x) p q).symm
  obtain ⟨hh,hm⟩ := factor_line ha he
  refine ⟨hh,fun t => ?_⟩
  change pathEval p (evalRingHom t ∘ x) = pathEval p (evalRingHom 1 ∘ x) * _
  rw [← show (evalRingHom t) (pathEval p x) = _ from path_eval_map (evalRingHom t) p x,
    ← show (evalRingHom 1) (pathEval p x) = _ from path_eval_map (evalRingHom 1) p x]
  change eval t (pathEval p x) = eval 1 (pathEval p x) * _
  conv_lhs => rw [hm,eval_mul,eval_C,eval_pow,eval_X]

end SelmerRank.HigherSiegel
