import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Rename

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial
open scoped Classical

namespace SelmerRank

theorem mvPolynomial_exists_eval_ne_zero {ι F : Type} [Finite ι] [Field F] [Infinite F]
    (P : MvPolynomial ι F) (hP : P≠0) : ∃ x : ι→F,MvPolynomial.eval x P≠0 := by
  by_contra! h
  apply hP
  obtain ⟨S,_,hS⟩ := (Set.infinite_univ (α:=F)).exists_subset_card_eq (P.totalDegree+1)
  exact MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _=>S)
    (fun i=>by rw [hS]; exact lt_of_le_of_lt (MvPolynomial.degreeOf_le_totalDegree P i) (Nat.lt_succ_self _))
    (fun x _=>h x)

/-- A monomial of nonzero coefficient survives restricting to its
support. Over an infinite field there is therefore a vector in that
coordinate subspace where the polynomial is nonzero. -/
theorem mvPolynomial_exists_supported_eval {ι F : Type} [Fintype ι] [Field F] [Infinite F]
    (P : MvPolynomial ι F) (m : ι→₀ℕ) (hm : m∈P.support) :
    ∃ x : ι→F,(∀ i∉m.support,x i=0) ∧ MvPolynomial.eval x P≠0 := by
  let S := {i // i∈m.support}
  let f : S→ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  let Q := P.killCompl hf
  let m' := m.comapDomain f hf.injOn
  have he : m'.mapDomain f=m :=
    Finsupp.mapDomain_comapDomain f hf m (fun i hi=>⟨⟨i,hi⟩,rfl⟩)
  have hQ : Q≠0 := by
    intro hz
    have h := congrArg (fun p : MvPolynomial S F=>p.coeff m') hz
    change (P.killCompl hf).coeff m'=0 at h
    rw [MvPolynomial.coeff_killCompl,he] at h
    exact (MvPolynomial.mem_support_iff.mp hm) h
  obtain ⟨y,hy⟩ := mvPolynomial_exists_eval_ne_zero Q hQ
  let x : ι→F := fun i=>if hi : i∈m.support then y ⟨i,hi⟩ else 0
  refine ⟨x,fun i hi=>dite_eq_right hi,?_⟩
  have h : MvPolynomial.eval y Q=MvPolynomial.eval x P := by
    change MvPolynomial.aeval y (P.killCompl hf)=MvPolynomial.aeval x P
    rw [MvPolynomial.killCompl,MvPolynomial.comp_aeval_apply]
    apply congrArg (fun z : ι→F=>MvPolynomial.aeval z P)
    funext i
    by_cases hi : i∈m.support
    · have hmem : i∈Set.range f := ⟨⟨i,hi⟩,rfl⟩
      rw [dite_eq_left hmem,MvPolynomial.aeval_X]
      have he : (Equiv.ofInjective f hf).symm ⟨i,hmem⟩=⟨i,hi⟩ := by
        change (Equiv.ofInjective f hf).symm ((Equiv.ofInjective f hf) ⟨i,hi⟩)=_
        exact Equiv.symm_apply_apply _ _
      rw [he]
      change y ⟨i,hi⟩=(if h : i∈m.support then y ⟨i,h⟩ else 0)
      rw [dite_eq_left hi]
    · have hmem : i∉Set.range f := by rintro ⟨j,rfl⟩; exact hi j.property
      rw [dite_eq_right hmem,map_zero]
      change 0=(if h : i∈m.support then y ⟨i,h⟩ else 0)
      rw [dite_eq_right hi]
  exact h ▸ hy

end SelmerRank
