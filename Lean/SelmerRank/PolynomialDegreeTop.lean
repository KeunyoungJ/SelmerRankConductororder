import SelmerRank.QuadricResolvent
import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank

variable {R : Type} [CommRing R]

/-- A degree upper bound together with the coefficient at that degree.
Keeping the top coefficient even when it vanishes permits algebraic
composition without additional nonvanishing assumptions. -/
def PolynomialDegreeTop (d : ℕ) (p : R[X]) (a : R) : Prop :=
  p.natDegree≤d ∧ p.coeff d=a

namespace PolynomialDegreeTop

theorem const (a : R) : PolynomialDegreeTop 0 (C a) a :=
  ⟨by simp,coeff_C_zero⟩

theorem linear (a b : R) : PolynomialDegreeTop 1 (C a*X+C b) a := by
  have h₁ : (C a*X).natDegree≤1 := (natDegree_C_mul_le a X).trans natDegree_X_le
  have h₂ : (C b).natDegree≤1 := by rw [natDegree_C]; decide
  refine ⟨(natDegree_add_le_of_le h₁ h₂).trans_eq (max_self _),?_⟩
  rw [coeff_add,coeff_C_mul,coeff_X_one,coeff_C_of_ne_zero (by decide),mul_one,add_zero]

theorem add {d : ℕ} {p q : R[X]} {a b : R}
    (hp : PolynomialDegreeTop d p a) (hq : PolynomialDegreeTop d q b) :
    PolynomialDegreeTop d (p+q) (a+b) :=
  ⟨(natDegree_add_le_of_le hp.1 hq.1).trans_eq (max_self _),by rw [coeff_add,hp.2,hq.2]⟩

theorem sub {d : ℕ} {p q : R[X]} {a b : R}
    (hp : PolynomialDegreeTop d p a) (hq : PolynomialDegreeTop d q b) :
    PolynomialDegreeTop d (p-q) (a-b) :=
  ⟨(natDegree_sub_le_of_le hp.1 hq.1).trans_eq (max_self _),by rw [coeff_sub,hp.2,hq.2]⟩

theorem mul {d e : ℕ} {p q : R[X]} {a b : R}
    (hp : PolynomialDegreeTop d p a) (hq : PolynomialDegreeTop e q b) :
    PolynomialDegreeTop (d+e) (p*q) (a*b) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1,by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1,hp.2,hq.2]⟩

theorem pow {d : ℕ} {p : R[X]} {a : R} (hp : PolynomialDegreeTop d p a) (n : ℕ) :
    PolynomialDegreeTop (n*d) (p^n) (a^n) := by
  induction n with
  | zero => simp [PolynomialDegreeTop]
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact ih.mul hp

theorem C_mul {d : ℕ} {p : R[X]} {a : R} (hp : PolynomialDegreeTop d p a) (c : R) :
    PolynomialDegreeTop d (C c*p) (c*a) := by
  simpa only [zero_add] using (const c).mul hp

theorem sum {ι : Type} (S : Finset ι) (d : ℕ) (p : ι → R[X]) (a : ι → R)
    (h : ∀ i∈S, PolynomialDegreeTop d (p i) (a i)) :
    PolynomialDegreeTop d (∑ i∈S,p i) (∑ i∈S,a i) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).1),?_⟩
  rw [finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

theorem degree_leading {d : ℕ} {p : R[X]} {a : R} (hp : PolynomialDegreeTop d p a) (ha : a≠0) :
    p.natDegree=d ∧ p.leadingCoeff=a := by
  have he : d≤p.natDegree := le_natDegree_of_ne_zero (hp.2 ▸ ha)
  have hd := le_antisymm hp.1 he
  exact ⟨hd,by rw [← coeff_natDegree,hd,hp.2]⟩

end PolynomialDegreeTop

end SelmerRank
