import SelmerRank.MvPolynomialAffineLine
import SelmerRank.PolynomialDegreeTop
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false
noncomputable section
open Polynomial MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

namespace PolynomialDegreeTop

theorem prod {κ : Type} (S : Finset κ) (d : κ→ℕ) (p : κ→R[X]) (a : κ→R)
    (h : ∀ i∈S, PolynomialDegreeTop (d i) (p i) (a i)) :
    PolynomialDegreeTop (∑ i∈S,d i) (∏ i∈S,p i) (∏ i∈S,a i) := by
  induction S using Finset.induction_on with
  | empty => simp [PolynomialDegreeTop]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))

end PolynomialDegreeTop

omit [Fintype ι] [DecidableEq ι] in
theorem mvPolynomialAffineLine_top {P : MvPolynomial ι R} {e : ℕ} (h : P.IsHomogeneous e)
    (a b : ι→R) :
    PolynomialDegreeTop e (mvPolynomialAffineLine a b P) (MvPolynomial.eval a P) := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp [PolynomialDegreeTop]
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial d c hd =>
    have he : ∑ i∈d.support,d i=e := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one,← Pi.one_def,hd]
    rw [mvPolynomialAffineLine, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial]
    change PolynomialDegreeTop e (Polynomial.C c*∏ i∈d.support,(Polynomial.C (a i)*Polynomial.X+Polynomial.C (b i))^(d i))
      (c*∏ i∈d.support,a i^(d i))
    have hh := PolynomialDegreeTop.prod d.support (fun i=>d i)
      (fun i=>(Polynomial.C (a i)*Polynomial.X+Polynomial.C (b i))^(d i))
      (fun i=>a i^(d i))
      (fun i _=>by simpa only [Nat.mul_one] using (PolynomialDegreeTop.linear (a i) (b i)).pow (d i))
    rw [he] at hh
    exact hh.C_mul c

omit [Fintype ι] in
theorem mvPolynomialCoordinateSlice_degree_le {P : MvPolynomial ι R} {e : ℕ}
    (h : P.IsHomogeneous e) (i : ι) (x : ι→R) :
    (mvPolynomialCoordinateSlice i x P).natDegree≤e := by
  let a : ι→R := fun j=>if j=i then 1 else 0
  let b : ι→R := Function.update x i 0
  have he : mvPolynomialCoordinateSlice i x P=mvPolynomialAffineLine a b P := by
    unfold mvPolynomialCoordinateSlice mvPolynomialAffineLine
    congr 2
    funext j
    by_cases hji : j=i
    · subst j; simp [a,b]
    · simp [a,b,hji]
  rw [he]
  exact (mvPolynomialAffineLine_top h a b).1

end SelmerRank
