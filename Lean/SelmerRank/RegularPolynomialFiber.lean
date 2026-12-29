import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

/-! Bound regular points of a square system
uniformly under specialization, even when other components have positive
dimension. The same argument applies to invariant slices and orbit charts. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R] {n : ℕ}

/-- The degree bound can depend on a fixed polynomial over the parameter
ring. No coefficient, residue field or chosen point enters it. -/
theorem boundedDifference (p : MvPolynomial (Fin n) R) :
    ∃ D : ℕ, ∀ {k : Type} [CommRing k] [Nontrivial k] (φ : R →+* k) (a : Fin n → k),
      ∃ g : Fin n → MvPolynomial (Fin n) k,
        (∀ i, (g i).totalDegree ≤ D) ∧
        (∀ i, eval a (g i) = eval a (pderiv i (MvPolynomial.map φ p))) ∧
        ∀ x, eval x (MvPolynomial.map φ p) - eval a (MvPolynomial.map φ p) =
          ∑ i, eval x (g i) * (x i - a i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun {k} _ _ φ a => ⟨fun _ => 0, ?_, ?_, ?_⟩⟩ <;> simp
  | add p q hp hq =>
    obtain ⟨D,hD⟩ := hp
    obtain ⟨E,hE⟩ := hq
    refine ⟨max D E, ?_⟩
    intro k _ _ φ a
    obtain ⟨g,hg,ga,gx⟩ := hD φ a
    obtain ⟨h,hh,ha,hx⟩ := hE φ a
    refine ⟨fun i => g i + h i, fun i => (totalDegree_add _ _).trans (max_le_max (hg i) (hh i)), ?_, ?_⟩
    · intro i
      simp only [map_add, ga, ha]
    · intro x
      simp only [map_add, add_mul, Finset.sum_add_distrib, ← gx, ← hx]
      ring
  | mul_X p j hp =>
    obtain ⟨D,hD⟩ := hp
    refine ⟨D+1, ?_⟩
    intro k _ _ φ a
    obtain ⟨g,hg,ga,gx⟩ := hD φ a
    let c := eval a (MvPolynomial.map φ p)
    refine ⟨fun i => g i * X j + C (if j = i then c else 0), ?_, ?_, ?_⟩
    · intro i
      apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (Nat.add_le_add (hg i) (by simp))) (by simp)
    · intro i
      by_cases h : j = i
      · subst j
        simp [ga,c]
        ring
      · simp [ga,h]
        ring
    · intro x
      simp only [map_mul, map_X, eval_X, eval_C, map_add, add_mul, Finset.sum_add_distrib]
      have h : (∑ i, (if j = i then c else 0) * (x i-a i)) = c*(x j-a j) := by
        simp [ite_mul]
      rw [h]
      simp_rw [mul_right_comm (eval x (g _)) (x j)]
      rw [← Finset.sum_mul, ← gx]
      unfold c
      ring

/-- A determinant of divided differences separates one regular solution
from every other solution. The determinant polynomials are independent. -/
theorem regularFiber_bound (p : Fin n → MvPolynomial (Fin n) R) :
    ∃ M : ℕ, ∀ {k : Type} [Field k] (φ : R →+* k) (y : Fin n → k)
      (S : Finset (Fin n → k)),
      (∀ a ∈ S, ∀ i, eval a (MvPolynomial.map φ (p i)) = y i) →
      (∀ a ∈ S, (Matrix.of fun i j => eval a (pderiv j (MvPolynomial.map φ (p i)))).det ≠ 0) →
      S.card ≤ M := by
  choose D hD using fun i => boundedDifference (p i)
  let N := ∑ i, D i
  refine ⟨Nat.card {m : Fin n →₀ ℕ | ∀ i, m i ≤ N}, ?_⟩
  intro k _ φ y S hy hj
  choose G hg ha hx using fun (a : ↥S) i => hD i φ a.val
  let A (a : ↥S) := Matrix.of (G a)
  have deg (a : ↥S) : (A a).det.totalDegree ≤ N := by
    rw [Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro σ _
    rw [Units.smul_def]
    apply (totalDegree_smul_le _ _).trans
    apply (totalDegree_finsetProd _ _).trans
    exact (Finset.sum_le_sum (fun i _ => hg a (σ i) i)).trans_eq (Equiv.sum_comp σ D)
  let v (a : ↥S) : restrictDegree (Fin n) k N :=
    ⟨(A a).det, restrictTotalDegree_le_restrictDegree (Fin n) k N
      ((mem_restrictTotalDegree _ _ _).mpr (deg a))⟩
  have diag (a : ↥S) : eval a.val (v a).val ≠ 0 := by
    change eval a.val (A a).det ≠ 0
    rw [RingHom.map_det]
    have he : (eval a.val).mapMatrix (A a) =
        Matrix.of fun i j => eval a.val (pderiv j (MvPolynomial.map φ (p i))) := by
      ext i j
      exact ha a i j
    rw [he]
    exact hj a.val a.property
  have off (a b : ↥S) (hne : a ≠ b) : eval b.val (v a).val = 0 := by
    change eval b.val (A a).det = 0
    rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨b.val - a.val, sub_ne_zero.mpr (fun h => hne (Subtype.ext h.symm)), ?_⟩
    funext i
    change (∑ j, eval b.val (G a i j) * (b.val j - a.val j)) = 0
    rw [← hx a i b.val, hy _ b.property, hy _ a.property, sub_self]
  have hlin : LinearIndependent k v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc a
    have he := congrArg (fun z : restrictDegree (Fin n) k N => eval a.val z.val) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      map_sum, map_zero, MvPolynomial.smul_eq_C_mul, map_mul, eval_C] at he
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [off b a hb, mul_zero])
      (by simp)] at he
    exact (mul_eq_zero.mp he).resolve_right (diag a)
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  exact hcard.trans_eq (Module.finrank_eq_nat_card_basis
    (basisRestrictSupport k {m : Fin n →₀ ℕ | ∀ i, m i ≤ N}))

end SelmerRank
