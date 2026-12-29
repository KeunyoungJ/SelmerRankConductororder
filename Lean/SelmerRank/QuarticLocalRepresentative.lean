import SelmerRank.QuarticInvariants
import SelmerRank.LocalOrdersDensity

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def BinaryQuartic.IsLocalIntegral (f : BinaryQuartic (LocalField v)) : Prop :=
  localValuation v f.a₀ ≤ 1 ∧ localValuation v f.a₁ ≤ 1 ∧ localValuation v f.a₂ ≤ 1 ∧
    localValuation v f.a₃ ≤ 1 ∧ localValuation v f.a₄ ≤ 1

theorem localValuation_nat_le (n : ℕ) : localValuation v (n:LocalField v) ≤ 1 := by
  exact (n:LocalIntegers v).property

theorem pointQuartic_integral_of_x_integral (A B x y : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (hx : localValuation v x ≤ 1)
    (he : y^2=x^3+A*x+B) : BinaryQuartic.IsLocalIntegral v (pointQuartic A x y) := by
  let w := localValuation v
  have hy : w y ≤ 1 := by
    have hh : w y^2 ≤ 1 := by
      rw [← map_pow,he]
      exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
        (by rw [map_pow]; exact pow_le_one₀ zero_le hx) (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hA).trans hx))) hB)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le (by simpa only [one_pow] using hh)
  have hnat (n : ℕ) : w n ≤ 1 := localValuation_nat_le v n
  unfold BinaryQuartic.IsLocalIntegral pointQuartic
  change w 1 ≤ 1 ∧ w 0 ≤ 1 ∧ w (-6*x) ≤ 1 ∧ w (8*y) ≤ 1 ∧ w (-3*x^2-4*A) ≤ 1
  simp only [map_one,map_zero,le_rfl,zero_le,true_and,map_mul,Valuation.map_neg]
  refine ⟨(mul_le_of_le_one_left zero_le (hnat 6)).trans hx,(mul_le_of_le_one_left zero_le (hnat 8)).trans hy,?_⟩
  exact (w.map_sub _ _).trans (max_le (by rw [map_mul,Valuation.map_neg,map_pow]; exact (mul_le_of_le_one_left zero_le (hnat 3)).trans (pow_le_one₀ zero_le hx))
    (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hnat 4)).trans hA))

theorem quartic_nonintegral_point_orders (A B x y : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (hx : 1 < localValuation v x)
    (he : y^2=x^3+A*x+B) :
    ∃ l : ℕ, 0 < l ∧ localValuation v x = WithZero.exp (2*(l:ℤ)) ∧
      localValuation v y = WithZero.exp (3*(l:ℤ)) := by
  let w := localValuation v
  have hx0 : w x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hbig : w x < w x^3 := by
    rw [show w x^3 = w x*(w x)^2 by rw [← pow_succ']]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans hx) (one_lt_pow₀ hx (by decide))
  have hAx : w (A*x) < w (x^3) := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le hA).trans_lt hbig
  have hB' : w B < w (x^3) := by rw [map_pow]; exact hB.trans_lt ((one_lt_pow₀ hx (by decide)))
  have hY : w y^2=w x^3 := by
    rw [← map_pow,he,w.map_add_eq_of_lt_left (show w B < w (x^3+A*x) from by rw [w.map_add_eq_of_lt_left hAx]; exact hB'),w.map_add_eq_of_lt_left hAx,map_pow]
  have hy0 : w y ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide)] at hY
    exact (pow_ne_zero 3 hx0) hY.symm
  let a := (w x).log
  let b := (w y).log
  have ha : w x = WithZero.exp a := (WithZero.exp_log hx0).symm
  have hb : w y = WithZero.exp b := (WithZero.exp_log hy0).symm
  have ha0 : 0 < a := by rw [ha,← WithZero.exp_zero,WithZero.exp_lt_exp] at hx; exact hx
  rw [ha,hb,← WithZero.exp_nsmul,← WithZero.exp_nsmul,nsmul_eq_mul,nsmul_eq_mul] at hY
  have h := WithZero.exp_injective hY
  let l := (a/2).toNat
  have hl : (l:ℤ)=a/2 := Int.toNat_of_nonneg (by omega)
  refine ⟨l,by omega,?_,?_⟩
  · rw [ha]
    congr 1
    omega
  · rw [hb]
    congr 1
    omega

def shiftedPointQuartic (_A B x y t : LocalField v) : BinaryQuartic (LocalField v) :=
  let u := y/x
  let e := u^2-x
  ⟨t^2,4*t*u,6*e,4*u*e/t,(e^2+4*B/x)/t^2⟩

theorem shiftedPointQuartic_integral (A B x y : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (hx : 1 < localValuation v x)
    (he : y^2=x^3+A*x+B) :
    ∃ t : LocalField v, t ≠ 0 ∧ BinaryQuartic.IsLocalIntegral v (shiftedPointQuartic v A B x y t) := by
  obtain ⟨l,hl,hxv,hyv⟩ := quartic_nonintegral_point_orders v A B x y hA hB hx he
  let w := localValuation v
  let t := algebraMap K (LocalField v) ((globalUniformizer v)^(l:ℤ):Kˣ)
  have ht : w t=WithZero.exp (-(l:ℤ)) := localValuation_uniformizer v _
  have ht0 : t ≠ 0 := (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr (Units.ne_zero _)
  have hx0 : x ≠ 0 := by intro hz; rw [hz,map_zero] at hx; exact (not_lt_of_ge zero_le) hx
  let u := y/x
  let e := u^2-x
  have hu : w u = WithZero.exp (l:ℤ) := by
    unfold u
    rw [map_div₀,hyv,hxv,← WithZero.exp_sub]
    congr 1
    ring
  have he' : e = A/x+B/x^2 := by
    dsimp [e,u]
    field_simp [hx0]
    linear_combination he
  have hB' : w (B/x) ≤ WithZero.exp (-2*(l:ℤ)) := by
    rw [map_div₀,hxv,div_eq_mul_inv,← WithZero.exp_neg]
    exact (mul_le_of_le_one_left zero_le hB).trans_eq rfl
  have he₀ : w e ≤ WithZero.exp (-2*(l:ℤ)) := by
    rw [he']
    apply (w.map_add _ _).trans
    apply max_le
    · rw [map_div₀,hxv,div_eq_mul_inv,← WithZero.exp_neg]
      exact (mul_le_of_le_one_left zero_le hA).trans_eq rfl
    · rw [map_div₀,map_pow,hxv,← WithZero.exp_nsmul,nsmul_eq_mul,div_eq_mul_inv,← WithZero.exp_neg]
      apply (mul_le_of_le_one_left zero_le hB).trans
      rw [WithZero.exp_le_exp]
      omega
  have hnat (n : ℕ) : w n ≤ 1 := localValuation_nat_le v n
  have he₁ : WithZero.exp (-2*(l:ℤ)) ≤ 1 := by rw [← WithZero.exp_zero,WithZero.exp_le_exp]; omega
  refine ⟨t,ht0,?_⟩
  change w (t^2) ≤ 1 ∧ w (4*t*u) ≤ 1 ∧ w (6*e) ≤ 1 ∧
    w (4*u*e/t) ≤ 1 ∧ w ((e^2+4*B/x)/t^2) ≤ 1
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [map_pow,ht,← WithZero.exp_nsmul,nsmul_eq_mul,← WithZero.exp_zero,WithZero.exp_le_exp]
    omega
  · rw [map_mul,map_mul,ht,hu,mul_assoc,← WithZero.exp_add]
    simpa using hnat 4
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hnat 6)).trans (he₀.trans he₁)
  · rw [map_div₀,map_mul,map_mul,hu,ht]
    have hh := mul_le_mul_of_nonneg_left he₀ (show 0 ≤ w 4*WithZero.exp (l:ℤ) from zero_le)
    apply (div_le_div_of_nonneg_right hh zero_le).trans
    rw [mul_assoc,div_eq_mul_inv,mul_assoc,← WithZero.exp_neg,← WithZero.exp_add,← WithZero.exp_add]
    rw [show (l:ℤ)+(-2)*(l:ℤ)+ -(-(l:ℤ))=0 by ring,WithZero.exp_zero,mul_one]
    exact hnat 4
  · rw [map_div₀,map_pow,ht,← WithZero.exp_nsmul,nsmul_eq_mul,div_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)]
    apply (w.map_add _ _).trans
    apply max_le
    · rw [map_pow]
      apply (pow_le_pow_left₀ zero_le he₀ 2).trans
      rw [← WithZero.exp_nsmul,nsmul_eq_mul,WithZero.exp_le_exp]
      omega
    · rw [show 4*B/x=4*(B/x) by ring,map_mul]
      apply (mul_le_of_le_one_left zero_le (hnat 4)).trans
      apply hB'.trans
      rw [WithZero.exp_le_exp]
      omega

theorem shiftedPointQuartic_eval (A B x y t : LocalField v) (hx : x ≠ 0) (ht : t ≠ 0)
    (he : y^2=x^3+A*x+B) (X Y : LocalField v) :
    (shiftedPointQuartic v A B x y t).eval X Y =
      t⁻¹^2*(pointQuartic A x y).eval (t*X+(y/x)*Y) Y := by
  have hu : (y/x)*x=y := div_mul_cancel₀ y hx
  have hh := pointQuartic_shift A B x y (y/x) ((y/x)^2-x) t X Y hu rfl he
  unfold shiftedPointQuartic BinaryQuartic.eval
  change t^2*X^4+4*t*(y/x)*X^3*Y+6*((y/x)^2-x)*X^2*Y^2+
    (4*(y/x)*((y/x)^2-x)/t)*X*Y^3+(((y/x)^2-x)^2+4*B/x)/t^2*Y^4 =
    t⁻¹^2*(pointQuartic A x y).eval (t*X+(y/x)*Y) Y
  field_simp [ht,hx] at hh ⊢
  linear_combination -hh

end SelmerRank
