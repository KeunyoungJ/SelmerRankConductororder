import SelmerRank.HigherCubicLangPolynomial

/-! The two polynomials used to solve a Frobenius translation on a
cubic with an additional quadratic term. Their product identity removes all root multiplicity tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "q" => Fintype.card k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L

def oddLangRhs (J A B : k) : L[X] := X^3 + C (φ J)*X^2 + C (φ A)*X + C (φ B)
def oddLangC (J A B : k) : L[X] := (X+X^q)*(X*X^q+C (φ A))+2*C (φ B)+2*C (φ J)*X*X^q
def oddLangH (J A B : k) (u : L) : L[X] := oddLangC J A B - C u*langD k +
  2*(oddLangRhs J A B)^(q/2+1)
def oddLangMinus (J A B : k) (u : L) : L[X] := oddLangC J A B - C u*langD k -
  2*(oddLangRhs J A B)^(q/2+1)
def oddLangK (J A B : k) (u : L) : L[X] :=
  (X*X^q-C (φ A))^2 - 4*C (φ B)*(X+X^q+C (φ J)) - 2*C u*oddLangC J A B + C u^2*langD k

theorem oddLang_rhs_power (J A B : k) : (oddLangRhs J A B)^q =
    (X^q)^3+C (φ J)*(X^q)^2+C (φ A)*X^q+C (φ B) := by
  apply Polynomial.funext
  intro x
  simp only [oddLangRhs,eval_pow,eval_add,eval_mul,eval_X,eval_C]
  change σ (x^3+φ J*x^2+φ A*x+φ B) = (σ x)^3+φ J*(σ x)^2+φ A*σ x+φ B
  simp only [map_add,map_mul,map_pow,(σ).commutes]

theorem oddLang_product (J A B : k) (u : L) (h : q % 2 = 1) :
    oddLangH J A B u * oddLangMinus J A B u = langD k * oddLangK J A B u := by
  have he : ((oddLangRhs J A B)^(q/2+1))^2 =
      oddLangRhs J A B*((X^q)^3+C (φ J)*(X^q)^2+C (φ A)*X^q+C (φ B)) := by
    rw [←pow_mul,show (q/2+1)*2 = q+1 by omega,pow_succ',oddLang_rhs_power]
  unfold oddLangH oddLangMinus
  rw [show ∀ a b : L[X], (a+2*b)*(a-2*b) = a^2-4*b^2 from by intros; ring,he]
  unfold oddLangK oddLangC langD oddLangRhs
  ring

theorem oddLang_degree (J A B : k) (u : L) (h : q % 2 = 1) :
    (oddLangH J A B u).natDegree = 2*q+1 ∧ (langD k).natDegree = 2*q := by
  have hq : 1 < q := Fintype.one_lt_card
  have hd : (langD k).natDegree = 2*q := by
    rw [langD,natDegree_pow,FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
  have hc : (oddLangC J A B).natDegree = 2*q+1 := by
    have h₁ : (X+X^q : L[X]).natDegree = q := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by simp; omega),natDegree_X_pow]
    have h₂ : (X*X^q+C (φ A) : L[X]).natDegree = 1+q := by
      rw [natDegree_add_C,natDegree_mul X_ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X,natDegree_X_pow]
    have h₃ : ((X+X^q)*(X*X^q+C (φ A)) : L[X]).natDegree = 2*q+1 := by
      rw [natDegree_mul (ne_zero_of_natDegree_gt (show 0 < _ by rw [h₁]; omega))
        (ne_zero_of_natDegree_gt (show 0 < _ by rw [h₂]; omega)),h₁,h₂]
      omega
    have h₄ : (2*C (φ B) : L[X]).natDegree ≤ 0 := natDegree_mul_le.trans (by simp)
    have h₅ : (2*C (φ J)*X*X^q : L[X]).natDegree ≤ 1+q := by
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow]
      have h₆ : (2*C (φ J) : L[X]).natDegree ≤ 0 := natDegree_mul_le.trans (by simp)
      exact Nat.add_le_add_right (natDegree_mul_le.trans (by rw [natDegree_X]; omega)) _
    rw [oddLangC,natDegree_add_eq_left_of_natDegree_lt,natDegree_add_eq_left_of_natDegree_lt,h₃]
    · exact h₄.trans_lt (by rw [h₃]; omega)
    · rw [natDegree_add_eq_left_of_natDegree_lt,h₃]
      · omega
      · exact h₄.trans_lt (by rw [h₃]; omega)
  have hr : (oddLangRhs J A B).natDegree ≤ 3 := by
    rw [oddLangRhs,natDegree_add_C]
    refine (natDegree_add_le _ _).trans ?_
    exact max_le ((natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))) ((natDegree_C_mul_le _ _).trans (by simp))
  refine ⟨?_,hd⟩
  have he : (oddLangC J A B - C u*langD k).natDegree = 2*q+1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, hc]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [hc,hd]; omega)
  rw [oddLangH,natDegree_add_eq_left_of_natDegree_lt,he]
  rw [he]
  apply natDegree_mul_le.trans_lt
  rw [natDegree_ofNat,natDegree_pow]
  rw [zero_add]
  exact (Nat.mul_le_mul_left _ hr).trans_lt (by omega)


theorem oddLang_root (J A B : k) (u : L) (h : q % 2 = 1) :
    ∃ x : L, eval x (oddLangH J A B u) = 0 ∧ eval x (oddLangK J A B u) = 0 := by
  have hd := oddLang_degree J A B u h
  have hD : langD k ≠ 0 := ne_zero_of_natDegree_gt (by rw [hd.2]; exact Nat.mul_pos (by decide) Fintype.card_pos)
  have hc : ¬IsCoprime (oddLangH J A B u) (oddLangK J A B u) := by
    intro he
    have hw := natDegree_le_of_dvd (he.dvd_of_dvd_mul_right
      ⟨oddLangMinus J A B u,(oddLang_product J A B u h).symm⟩) hD
    rw [hd.1,hd.2] at hw
    omega
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L (oddLangH J A B u) (oddLangK J A B u)] at hc
  push Not at hc
  simpa only [Polynomial.coe_aeval_eq_eval] using hc


end SelmerRank.HigherRecord

