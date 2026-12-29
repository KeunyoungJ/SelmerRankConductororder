import SelmerRank.LocalPolynomialRootBalls
import Mathlib.Algebra.Polynomial.Taylor

set_option autoImplicit false
noncomputable section
open Polynomial MeasureTheory
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem residueThreshold_lt_one {n : ℕ} (hn : 0 < n) : residueThreshold n < 1 := by
  rw [residueThreshold,← WithZero.exp_zero,WithZero.exp_lt_exp]
  omega

theorem polynomial_eval_congr (P : (LocalIntegers v)[X]) (x y : LocalIntegers v) (k : ℕ)
    (h : localValuation v ((y:LocalField v)-x) ≤ residueThreshold k) :
    localValuation v ((↑(P.eval y) : LocalField v)-(↑(P.eval x) : LocalField v)) ≤ residueThreshold k := by
  obtain ⟨a,ha⟩ := Polynomial.sub_dvd_eval_sub y x P
  change localValuation v ((P.eval y-P.eval x:LocalIntegers v):LocalField v) ≤ _
  rw [ha]
  change localValuation v (((y:LocalField v)-x)*a) ≤ _
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le a.property).trans h

theorem polynomial_derivative_unit_stable (P : (LocalIntegers v)[X]) (x y : LocalIntegers v)
    (h : localValuation v ((y:LocalField v)-x) ≤ residueThreshold 1)
    (hx : localValuation v (↑(P.derivative.eval x) : LocalField v) = 1) :
    localValuation v (↑(P.derivative.eval y) : LocalField v) = 1 := by
  have hh := (polynomial_eval_congr v P.derivative x y 1 h).trans_lt (residueThreshold_lt_one (by decide))
  have ht := (localValuation v).map_add_eq_of_lt_right (x:=(↑(P.derivative.eval y) : LocalField v)-(↑(P.derivative.eval x) : LocalField v))
    (y:=(↑(P.derivative.eval x) : LocalField v)) (by rwa [hx])
  rw [sub_add_cancel,hx] at ht
  exact ht

/-- On a residue ball with unit derivative, the polynomial preserves the
valuation of every displacement from its center. -/
theorem polynomial_smooth_distance (P : (LocalIntegers v)[X]) (x y : LocalIntegers v)
    (h : localValuation v ((y:LocalField v)-x) ≤ residueThreshold 1)
    (hx : localValuation v (↑(P.derivative.eval x) : LocalField v) = 1) :
    localValuation v ((↑(P.eval y) : LocalField v)-(↑(P.eval x) : LocalField v)) =
      localValuation v ((y:LocalField v)-x) := by
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add P x (y-x)
  rw [show x+(y-x)=y by ring] at hc
  have he : P.eval y-P.eval x = (y-x)*(P.derivative.eval x+c*(y-x)) := by
    rw [← hc]
    ring
  change localValuation v ((P.eval y-P.eval x:LocalIntegers v):LocalField v) = _
  rw [he]
  change localValuation v (((y:LocalField v)-x)*
    ((↑(P.derivative.eval x) : LocalField v)+(c:LocalField v)*((y:LocalField v)-x))) = _
  rw [map_mul]
  have hh : localValuation v ((c:LocalField v)*((y:LocalField v)-x)) <
      localValuation v (↑(P.derivative.eval x) : LocalField v) := by
    rw [hx,map_mul]
    exact ((mul_le_of_le_one_left zero_le c.property).trans h).trans_lt (residueThreshold_lt_one (by decide))
  rw [(localValuation v).map_add_eq_of_lt_left hh,hx,mul_one]

theorem polynomial_newton_step (P : (LocalIntegers v)[X]) (x : LocalIntegers v)
    (k : ℕ) (hk : 0 < k) (hx : localValuation v (↑(P.eval x) : LocalField v) ≤ residueThreshold k)
    (hu : localValuation v (↑(P.derivative.eval x) : LocalField v) = 1) :
    ∃ y : LocalIntegers v,
      localValuation v ((y:LocalField v)-x) ≤ residueThreshold k ∧
      localValuation v (↑(P.eval y) : LocalField v) ≤ residueThreshold (2*k) ∧
      localValuation v (↑(P.derivative.eval y) : LocalField v) = 1 := by
  let z : LocalField v := -(↑(P.eval x) : LocalField v)/(↑(P.derivative.eval x) : LocalField v)
  have hz : localValuation v z ≤ residueThreshold k := by
    unfold z
    rw [map_div₀,(localValuation v).map_neg,hu,div_one]
    exact hx
  let a : LocalIntegers v := ⟨z,(hz.trans_lt (residueThreshold_lt_one hk)).le⟩
  let y := x+a
  have hy : (y:LocalField v)-x = z := by change (x:LocalField v)+z-x=z; ring
  have hn : (↑(P.derivative.eval x) : LocalField v) ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    exact zero_ne_one hu
  have hyz : localValuation v ((y:LocalField v)-x) ≤ residueThreshold k := by rw [hy]; exact hz
  refine ⟨y,hyz,?_,polynomial_derivative_unit_stable v P x y
    (hyz.trans (residueThreshold_antitone hk)) hu⟩
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add P x a
  have he := congrArg (fun w : LocalIntegers v => (w:LocalField v)) hc
  change (c:LocalField v)*z^2+(↑(P.derivative.eval x) : LocalField v)*z+(↑(P.eval x) : LocalField v) =
    (↑(P.eval y) : LocalField v) at he
  have hc' : (↑(P.derivative.eval x) : LocalField v)*z+(↑(P.eval x) : LocalField v)=0 := by
    unfold z
    field_simp [hn]
    ring
  rw [add_assoc,hc',add_zero] at he
  rw [← he,map_mul,map_pow,← residueThreshold_pow k 2]
  exact (mul_le_of_le_one_left zero_le c.property).trans (pow_le_pow_left₀ zero_le hz _)

/-- Every smooth root modulo the maximal ideal lifts at every finite precision. -/
theorem polynomial_smooth_lift (P : (LocalIntegers v)[X]) (x : LocalIntegers v)
    (hx : localValuation v (↑(P.eval x) : LocalField v) ≤ residueThreshold 1)
    (hu : localValuation v (↑(P.derivative.eval x) : LocalField v) = 1) (j : ℕ) (hj : 0 < j) :
    ∃ y : LocalIntegers v, localValuation v ((y:LocalField v)-x) ≤ residueThreshold 1 ∧
      localValuation v (↑(P.eval y) : LocalField v) ≤ residueThreshold j ∧
      localValuation v (↑(P.derivative.eval y) : LocalField v) = 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj' : j=0
    · subst j
      exact ⟨x,by simp [residueThreshold],hx,hu⟩
    · obtain ⟨y,hy,hyj,hyu⟩ := ih (Nat.pos_of_ne_zero hj')
      obtain ⟨w,hw,hwj,hwu⟩ := polynomial_newton_step v P y j (Nat.pos_of_ne_zero hj') hyj hyu
      refine ⟨w,?_,hwj.trans (residueThreshold_antitone (by omega)),hwu⟩
      have hh := (localValuation v).map_add ((w:LocalField v)-y) ((y:LocalField v)-x)
      rw [sub_add_sub_cancel] at hh
      exact hh.trans (max_le (hw.trans (residueThreshold_antitone (by omega))) hy)

theorem polynomial_smooth_mass (P : (LocalIntegers v)[X]) (x : LocalIntegers v)
    (hx : localValuation v (↑(P.eval x) : LocalField v) ≤ residueThreshold 1)
    (hu : localValuation v (↑(P.derivative.eval x) : LocalField v) = 1) (j : ℕ) (hj : 0 < j) :
    (localHaar v).real {y : LocalIntegers v | localValuation v ((y:LocalField v)-x) ≤ residueThreshold 1 ∧
      localValuation v (↑(P.eval y) : LocalField v) ≤ residueThreshold j} = 1/primeNorm v^j := by
  obtain ⟨w,hw,hwj,hwu⟩ := polynomial_smooth_lift v P x hx hu j hj
  have he : {y : LocalIntegers v | localValuation v ((y:LocalField v)-x) ≤ residueThreshold 1 ∧
      localValuation v (↑(P.eval y) : LocalField v) ≤ residueThreshold j} =
      {y : LocalIntegers v | localValuation v ((y:LocalField v)-w) ≤ residueThreshold j} := by
    ext y
    constructor
    · rintro ⟨hy,hyj⟩
      have hnear : localValuation v ((y:LocalField v)-w) ≤ residueThreshold 1 := by
        rw [show (y:LocalField v)-w = (y-x)-(w-x) by ring]
        exact ((localValuation v).map_sub _ _).trans (max_le hy hw)
      change localValuation v ((y:LocalField v)-w) ≤ residueThreshold j
      rw [← polynomial_smooth_distance v P w y hnear hwu]
      exact ((localValuation v).map_sub _ _).trans (max_le hyj hwj)
    · intro hy
      refine ⟨?_,?_⟩
      · rw [show (y:LocalField v)-x = (y-w)+(w-x) by ring]
        exact ((localValuation v).map_add _ _).trans (max_le (hy.trans (residueThreshold_antitone hj)) hw)
      · have hh := polynomial_eval_congr v P w y j hy
        have hs := (localValuation v).map_add ((↑(P.eval y) : LocalField v)-(↑(P.eval w) : LocalField v)) (↑(P.eval w) : LocalField v)
        rw [sub_add_cancel] at hs
        exact hs.trans (max_le hh hwj)
  rw [he,localResidueBall_mass]

end SelmerRank
