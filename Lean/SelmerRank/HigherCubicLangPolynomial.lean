import SelmerRank.HigherCubicSmooth

/-! The two polynomials used to solve a Frobenius translation on a
short cubic. Their product identity removes all root multiplicity tests. -/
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

def langRhs (A B : k) : L[X] := X^3 + C (φ A)*X + C (φ B)
def langD (k : Type) [Field k] [Fintype k] : (AlgebraicClosure k)[X] :=
  (X ^ Fintype.card k - X)^2
def langC (A B : k) : L[X] := (X+X^q)*(X*X^q+C (φ A))+2*C (φ B)
def langH (A B : k) (u : L) : L[X] := langC A B - C u*langD k +
  2*(langRhs A B)^(q/2+1)
def langMinus (A B : k) (u : L) : L[X] := langC A B - C u*langD k -
  2*(langRhs A B)^(q/2+1)
def langK (A B : k) (u : L) : L[X] :=
  (X*X^q-C (φ A))^2 - 4*C (φ B)*(X+X^q) - 2*C u*langC A B + C u^2*langD k

theorem lang_rhs_power (A B : k) : (langRhs A B)^q =
    (X^q)^3+C (φ A)*X^q+C (φ B) := by
  apply Polynomial.funext
  intro x
  simp only [langRhs,eval_pow,eval_add,eval_mul,eval_X,eval_C]
  change σ (x^3+φ A*x+φ B) = (σ x)^3+φ A*σ x+φ B
  rw [map_add,map_add,map_mul,map_pow,(σ).commutes,(σ).commutes]

theorem lang_product (A B : k) (u : L) (h : q % 2 = 1) :
    langH A B u * langMinus A B u = langD k * langK A B u := by
  have he : ((langRhs A B)^(q/2+1))^2 =
      langRhs A B*((X^q)^3+C (φ A)*X^q+C (φ B)) := by
    rw [←pow_mul,show (q/2+1)*2 = q+1 by omega,pow_succ',lang_rhs_power]
  unfold langH langMinus
  rw [show ∀ a b : L[X], (a+2*b)*(a-2*b) = a^2-4*b^2 from by intros; ring,he]
  unfold langK langC langD langRhs
  ring

theorem lang_degree (A B : k) (u : L) (h : q % 2 = 1) :
    (langH A B u).natDegree = 2*q+1 ∧ (langD k).natDegree = 2*q := by
  have hq : 1 < q := Fintype.one_lt_card
  have hd : (langD k).natDegree = 2*q := by
    rw [langD,natDegree_pow,FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
  have hc : (langC A B).natDegree = 2*q+1 := by
    have h₁ : (X+X^q : L[X]).natDegree = q := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by simp; omega),natDegree_X_pow]
    have h₂ : (X*X^q+C (φ A) : L[X]).natDegree = 1+q := by
      rw [natDegree_add_C,natDegree_mul X_ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X,natDegree_X_pow]
    have h₃ : ((X+X^q)*(X*X^q+C (φ A)) : L[X]).natDegree = 2*q+1 := by
      rw [natDegree_mul (ne_zero_of_natDegree_gt (show 0 < _ by rw [h₁]; omega))
        (ne_zero_of_natDegree_gt (show 0 < _ by rw [h₂]; omega)),h₁,h₂]
      omega
    rw [langC,natDegree_add_eq_left_of_natDegree_lt,h₃]
    have h₄ : (2*C (φ B) : L[X]).natDegree ≤ 0 :=
      natDegree_mul_le.trans (by simp)
    exact h₄.trans_lt (by rw [h₃]; omega)
  have hr : (langRhs A B).natDegree ≤ 3 := by
    rw [langRhs,natDegree_add_C]
    refine (natDegree_add_le _ _).trans ?_
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  refine ⟨?_,hd⟩
  have he : (langC A B - C u*langD k).natDegree = 2*q+1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, hc]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [hc,hd]; omega)
  rw [langH,natDegree_add_eq_left_of_natDegree_lt,he]
  rw [he]
  apply natDegree_mul_le.trans_lt
  rw [natDegree_ofNat,natDegree_pow]
  rw [zero_add]
  exact (Nat.mul_le_mul_left _ hr).trans_lt (by omega)


theorem lang_root (A B : k) (u : L) (h : q % 2 = 1) :
    ∃ x : L, eval x (langH A B u) = 0 ∧ eval x (langK A B u) = 0 := by
  have hd := lang_degree A B u h
  have hD : langD k ≠ 0 := ne_zero_of_natDegree_gt (by rw [hd.2]; exact Nat.mul_pos (by decide) Fintype.card_pos)
  have hc : ¬IsCoprime (langH A B u) (langK A B u) := by
    intro he
    have hw := natDegree_le_of_dvd (he.dvd_of_dvd_mul_right
      ⟨langMinus A B u,(lang_product A B u h).symm⟩) hD
    rw [hd.1,hd.2] at hw
    omega
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L (langH A B u) (langK A B u)] at hc
  push Not at hc
  simpa only [Polynomial.coe_aeval_eq_eval] using hc


end SelmerRank.HigherRecord
