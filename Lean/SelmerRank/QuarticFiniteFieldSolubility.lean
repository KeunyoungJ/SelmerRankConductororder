import SelmerRank.QuarticLocalPlaceWeight
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Splits

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {k : Type} [Field k] [Fintype k]
local notation "q" => Fintype.card k

theorem field_dvd_of_vanish (P : k[X]) (hP : ∀ x : k,P.eval x=0) :
    ((X:k[X])^q-X) ∣ P := by
  by_cases h : P = 0
  · rw [h]
    exact dvd_zero _
  have hs : ((X:k[X])^q-X).Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card,←Finset.card_def,Finset.card_univ]
  apply hs.dvd_of_roots_le_roots (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card)
  rw [FiniteField.roots_X_pow_card_sub_X,Multiset.le_iff_subset Finset.univ.nodup]
  exact fun x _ => (mem_roots h).mpr (hP x)

theorem field_sq_dvd_of_vanish (P : k[X]) (hP : ∀ x : k,P.eval x=0)
    (hD : ∀ x : k,P.derivative.eval x=0) : ((X:k[X])^q-X)^2 ∣ P := by
  obtain ⟨B,hB⟩ := field_dvd_of_vanish P hP
  have he (x : k) : B.eval x = 0 := by
    have h := hD x
    rw [hB,derivative_mul,derivative_sub,derivative_X_pow,derivative_X,Nat.cast_card_eq_zero k,
      C_0,zero_mul,zero_sub,eval_add,eval_mul,eval_mul,eval_neg,eval_one,eval_sub,
      eval_pow,eval_X,FiniteField.pow_card,sub_self] at h
    simpa using h
  obtain ⟨C,hC⟩ := field_dvd_of_vanish B he
  refine ⟨C,?_⟩
  rw [hB,hC,pow_two,mul_assoc]

theorem nonsquare_quartic_dvd (hchar : ringChar k ≠ 2) (hq : 6 < q)
    (f : k[X]) (hdeg : f.natDegree ≤ 4)
    (hn : ∀ x : k, f.eval x ≠ 0 → ¬IsSquare (f.eval x))
    (hr : ∀ x : k, f.eval x = 0 → f.derivative.eval x = 0) :
    f ∣ f.derivative ^ 2 := by
  let T := (X:k[X])^q - X
  let n := q/2
  let F := f^(n+1)
  let G := 2*F+2*f+T*f.derivative
  have hT : T ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card
  have hTx (x : k) : T.eval x = 0 := by simp [T,FiniteField.pow_card]
  have hT' : T.derivative = -1 := by
    rw [show T = _ from rfl,derivative_sub,derivative_X_pow,derivative_X,Nat.cast_card_eq_zero k,
      C_0,zero_mul,zero_sub]
  have hpower (x : k) (hx : f.eval x ≠ 0) : (f.eval x)^n = -1 :=
    (FiniteField.pow_dichotomy hchar hx).resolve_left
      (fun e => hn x hx ((FiniteField.isSquare_iff hchar hx).mpr e))
  have hFx (x : k) : F.eval x = -f.eval x := by
    rw [show F = _ from rfl,eval_pow,pow_succ]
    by_cases hx : f.eval x = 0
    · rw [hx,mul_zero,neg_zero]
    · rw [hpower x hx,neg_one_mul]
  have hnu : 2*(n+1 : k)=1 := by
    have hq' : 2*(n+1) = q+1 := by
      have ho := FiniteField.odd_card_of_char_ne_two hchar
      unfold n
      omega
    have h : ((2*(n+1):ℕ) : k) = ((q+1:ℕ):k) := congrArg _ hq'
    push_cast at h
    simpa only [Nat.cast_card_eq_zero k,zero_add] using h
  have hF' : 2*F.derivative = f^n * f.derivative := by
    have hh := congrArg (C : k →+* k[X]) hnu
    rw [map_mul,map_ofNat,map_one] at hh
    change 2*(f^(n+1)).derivative = _
    rw [derivative_pow_succ,←mul_assoc,←mul_assoc,hh,one_mul]
  have hG' : G.derivative = f^n*f.derivative + f.derivative + T*f.derivative.derivative := by
    unfold G
    simp only [derivative_add,derivative_mul,derivative_ofNat,zero_mul,zero_add,hF',hT']
    ring
  have hg (x : k) : G.eval x = 0 := by
    simp [G,hFx,hTx]
  have hg' (x : k) : G.derivative.eval x = 0 := by
    rw [hG',eval_add,eval_add,eval_mul,eval_pow,eval_mul,hTx]
    by_cases hx : f.eval x = 0
    · simp [hr x hx]
    · simp [hpower x hx]
  obtain ⟨U,hU⟩ := field_sq_dvd_of_vanish G hg hg'
  change G = T^2*U at hU
  have he : 2*f*G.derivative-f.derivative*G = T*(2*f*f.derivative.derivative-f.derivative^2) := by
    rw [hG']
    unfold G F
    rw [pow_succ]
    ring
  rw [hU,derivative_mul,derivative_sq,hT',map_ofNat] at he
  have hv : T ∣ 2*f*f.derivative.derivative-f.derivative^2+4*f*U := by
    refine ⟨2*f*U.derivative-f.derivative*U,?_⟩
    apply mul_left_cancel₀ hT
    linear_combination -he
  have hTd : T.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card
  have hfd : f.derivative.natDegree ≤ 3 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hdeg 1)
  have hud : U.natDegree ≤ 2 := by
    by_cases hu : U = 0
    · simp [hu]
    have hgd : G.natDegree ≤ 2*q+2 := by
      unfold G F
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_ofNat,natDegree_pow]
          have hh := Nat.mul_le_mul_left (n+1) hdeg
          have ho := FiniteField.odd_card_of_char_ne_two hchar
          unfold n at *
          omega
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_ofNat]
          omega
      · exact natDegree_mul_le.trans (by omega)
    rw [hU,natDegree_mul (pow_ne_zero _ hT) hu,natDegree_pow,hTd] at hgd
    omega
  have hw : 2*f*f.derivative.derivative-f.derivative^2+4*f*U = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hv
    rw [hTd]
    apply lt_of_le_of_lt _ hq
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have hd := natDegree_derivative_le f.derivative
        refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
        rw [natDegree_ofNat]
        omega
      · rw [natDegree_pow]
        omega
    · refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
      rw [natDegree_ofNat]
      omega
  exact ⟨2*f.derivative.derivative+4*U,by linear_combination -hw⟩

omit [Fintype k] in
theorem quartic_depressed_of_dvd (f : BinaryQuartic k) (h2 : (2:k) ≠ 0)
    (ha : f.a₀ ≠ 0) (hb : f.a₁ = 0)
    (hdiv : f.affinePolynomial ∣ f.affinePolynomial.derivative^2) :
    f.a₃ = 0 ∧ f.a₂^2 - 4*f.a₀*f.a₄ = 0 := by
  let R := C (-(8*f.a₀*f.a₃))*X^3+C (4*(f.a₂^2-4*f.a₀*f.a₄))*X^2+C (4*f.a₂*f.a₃)*X+C (f.a₃^2)
  have hR : R = f.affinePolynomial.derivative^2-f.affinePolynomial*(C (16*f.a₀)*X^2) := by
    simp [R,BinaryQuartic.affinePolynomial,hb,derivative_mul,derivative_add,map_ofNat]
    ring
  have hd : f.affinePolynomial ∣ R := by
    rw [hR]
    exact dvd_sub hdiv (dvd_mul_right _ _)
  have hdeg : 4 ≤ f.affinePolynomial.natDegree := by
    apply le_natDegree_of_ne_zero
    simpa [BinaryQuartic.affinePolynomial,coeff_add,coeff_C_mul,coeff_X_pow] using ha
  have hRdeg : R.natDegree ≤ 3 := by
    unfold R
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add])
        · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; decide)
      · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; decide)
    · rw [natDegree_C]; decide
  have hz := eq_zero_of_dvd_of_natDegree_lt hd (by omega)
  have h8 : (8:k) ≠ 0 := by rw [show (8:k) = 2^3 by ring]; exact pow_ne_zero _ h2
  have h4 : (4:k) ≠ 0 := by rw [show (4:k) = 2^2 by ring]; exact pow_ne_zero _ h2
  have h3 := congrArg (fun P : k[X] => P.coeff 3) hz
  have hc := congrArg (fun P : k[X] => P.coeff 2) hz
  simp only [R,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h3 hc
  norm_num at h3 hc
  exact ⟨h3.resolve_left (not_or.mpr ⟨h8,ha⟩),
    hc.resolve_left h4⟩

theorem disc_invariant_of_depressed_square {R : Type} [CommRing R] (f : BinaryQuartic R)
    (hb : f.a₁ = 0) (hd : f.a₃^2 = 0) (he : (f.a₂^2-4*f.a₀*f.a₄)^2 = 0) :
    f.discInvariant = 0 := by
  unfold BinaryQuartic.discInvariant BinaryQuartic.I BinaryQuartic.J
  rw [hb,hd]
  linear_combination (432*f.a₀*f.a₄)*he

end SelmerRank
