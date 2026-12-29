import SelmerRank.HomogeneousDiscriminant
import SelmerRank.TernaryCubicAction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank

variable {R : Type} [CommRing R] {n e : ℕ}

theorem homogeneous_evaluation_scale {P : MvPolynomial (Fin (n+1)) R} (h : P.IsHomogeneous e)
    (a : R) (x : Fin (n+1)→R) :
    MvPolynomial.eval (fun i=>a*x i) P=a^e*MvPolynomial.eval x P := by
  induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => rw [map_add,map_add,ihp,ihq,mul_add]
  | monomial d r hd =>
    rw [MvPolynomial.eval_monomial,MvPolynomial.eval_monomial]
    simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    have he : ∑ i∈d.support,d i=e := by
      change Finsupp.weight (fun _ : Fin (n+1)=>(1:ℕ)) d=e at hd
      rw [← Finsupp.degree_eq_weight_one] at hd
      exact hd
    rw [he]
    ring

def mvPolynomialDehomogenize (P : MvPolynomial (Fin (n+1)) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons 1 MvPolynomial.X) P

theorem mvPolynomialDehomogenize_eval (P : MvPolynomial (Fin (n+1)) ℤ) (y : Fin n→R) :
    MvPolynomial.eval₂ (Int.castRingHom R) y (mvPolynomialDehomogenize P)=
      MvPolynomial.eval₂ (Int.castRingHom R) (Fin.cons 1 y) P := by
  unfold mvPolynomialDehomogenize
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂_C,MvPolynomial.eval₂_C]
  | add p q hp hq => simp only [map_add,MvPolynomial.eval₂_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval₂_mul,hp,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂_X]
    congr 1
    cases i using Fin.cases <;> simp

theorem homogeneous_exists_direction (P : MvPolynomial (Fin (n+1)) ℤ)
    (h : P.IsHomogeneous e) (hne : P≠0) :
    ∃ u : Fin n→ℤ, MvPolynomial.eval (Fin.cons 1 u) P≠0 := by
  by_contra hnot
  push Not at hnot
  have hz : mvPolynomialDehomogenize P=0 := by
    apply MvPolynomial.funext
    intro u
    rw [← MvPolynomial.eval₂_id,show RingHom.id ℤ=Int.castRingHom ℤ from Subsingleton.elim _ _,
      mvPolynomialDehomogenize_eval,show Int.castRingHom ℤ=RingHom.id ℤ from Subsingleton.elim _ _,
      MvPolynomial.eval₂_id,map_zero]
    exact hnot u
  let P' := MvPolynomial.map (Int.castRingHom ℚ) P
  have hz' : P'=0 := by
    apply MvPolynomial.funext_set (fun i=>if i=0 then {0}ᶜ else Set.univ)
    · intro i
      split
      · exact (Set.finite_singleton 0).infinite_compl
      · exact Set.infinite_univ
    · intro x hx
      have hx0 : x 0≠0 := by
        have hh := hx (0:Fin (n+1)) (Set.mem_univ _)
        simpa using hh
      let y : Fin n→ℚ := fun i=>x i.succ/x 0
      have hy : (fun i=>x 0*Fin.cons (α:=fun _=>ℚ) 1 y i)=x := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          change x 0*(x i.succ/x 0)=x i.succ
          exact mul_div_cancel₀ _ hx0
      have heval : MvPolynomial.eval (Fin.cons 1 y) P'=0 := by
        rw [MvPolynomial.eval_map,← mvPolynomialDehomogenize_eval,hz,MvPolynomial.eval₂_zero]
      rw [← hy,homogeneous_evaluation_scale (h.map _) (x 0) (Fin.cons 1 y),heval,mul_zero,map_zero]
  exact hne ((MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective) (hz'.trans (map_zero _).symm))

/-- Unimodular shear sending the first-coordinate axis to (1,u). -/
def mvPolynomialShear (u : Fin n→R) : MvPolynomial (Fin (n+1)) R →ₐ[R] MvPolynomial (Fin (n+1)) R :=
  MvPolynomial.bind₁ (Fin.cons (MvPolynomial.X 0)
    (fun i=>MvPolynomial.X i.succ+MvPolynomial.C (u i)*MvPolynomial.X 0))

theorem mvPolynomialShear_inverse (u : Fin n→R) :
    (mvPolynomialShear (-u)).comp (mvPolynomialShear u)=AlgHom.id R _ := by
  ext i : 1
  change mvPolynomialShear (-u) (mvPolynomialShear u (MvPolynomial.X i))=MvPolynomial.X i
  cases i using Fin.cases with
  | zero => simp [mvPolynomialShear]
  | succ i =>
    simp [mvPolynomialShear,map_add,map_mul]

def mvPolynomialShearEquiv (u : Fin n→R) : MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin (n+1)) R :=
  AlgEquiv.ofAlgHom (mvPolynomialShear u) (mvPolynomialShear (-u))
    (by simpa only [neg_neg] using mvPolynomialShear_inverse (-u)) (mvPolynomialShear_inverse u)

theorem mvPolynomialShear_finSuccEquiv (u : Fin n→R) (P : MvPolynomial (Fin (n+1)) R) :
    MvPolynomial.finSuccEquiv R n (mvPolynomialShear u P)=
      mvPolynomialAffineLine (Fin.cons 1 (fun i=>MvPolynomial.C (u i))) (Fin.cons 0 MvPolynomial.X)
        (MvPolynomial.map (MvPolynomial.C : R→+*MvPolynomial (Fin n) R) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialShear,mvPolynomialAffineLine,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,MvPolynomial.map_X]
    congr 1
    cases i using Fin.cases with
    | zero => simp [mvPolynomialShear,mvPolynomialAffineLine,MvPolynomial.finSuccEquiv_X_zero]
    | succ i =>
      simp [mvPolynomialShear,mvPolynomialAffineLine,MvPolynomial.finSuccEquiv_apply,add_comm]

end SelmerRank
