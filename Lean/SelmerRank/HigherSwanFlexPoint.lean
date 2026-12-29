import SelmerRank.HigherSwanFlex

/-! Coordinates of the nonzero three-torsion and the four roots of the
division polynomial in an arbitrary Weierstrass equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] (W : WeierstrassCurve F)

theorem swan_flex_point (x y : F) (h : W.toAffine.Nonsingular x y)
    (h₃ : 3 • Affine.Point.some x y h = 0) :
    W.Ψ₃.eval x = 0 ∧ swanPartialY W x y ≠ 0 := by
  let P := Affine.Point.some x y h
  have he : P + P = -P := by
    apply eq_neg_of_add_eq_zero_left
    rw [←two_nsmul,←succ_nsmul]
    exact h₃
  have hn : y ≠ W.toAffine.negY x y := by
    intro hy
    have e : P + P = 0 := Affine.Point.add_self_of_Y_eq hy
    exact Affine.Point.some_ne_zero h (neg_eq_zero.mp (he.symm.trans e))
  have hb : swanPartialY W x y ≠ 0 := by
    rw [←sub_ne_zero,Affine.negY] at hn
    simp only [swanPartialY]
    convert hn using 1
    ring
  have hx : W.toAffine.addX x x (W.toAffine.slope x x y y) = x := by
    unfold P at he
    rw [Affine.Point.add_self_of_Y_ne hn,Affine.Point.neg_some] at he
    exact (Affine.Point.some.inj he).1
  rw [Affine.slope_of_Y_ne rfl hn,Affine.addX,Affine.negY] at hx
  simp only [toAffine] at hx
  have e := swan_flex_identity W x y h.1
  simp only [swanPartialX,swanPartialY] at e hb
  rw [show y - (-y - W.a₁*x-W.a₃) = 2*y+W.a₁*x+W.a₃ by ring] at hx
  refine ⟨?_,hb⟩
  linear_combination (norm:=(field_simp [hb]; ring)) e-(2*y+W.a₁*x+W.a₃)^2*hx

theorem swan_point_x_eq (x y z : F) (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular x z) :
    Affine.Point.some x y h = Affine.Point.some x z h' ∨
      Affine.Point.some x y h = -Affine.Point.some x z h' := by
  have hy := h.1
  have hz := h'.1
  rw [Affine.equation_iff'] at hy hz
  have h₀ : (y-z)*(y-W.toAffine.negY x z) = 0 := by
    rw [Affine.negY]
    linear_combination hy-hz
  rcases mul_eq_zero.mp h₀ with h₁|h₂
  · left
    rw [sub_eq_zero] at h₁
    subst y
    rfl
  · right
    rw [Affine.Point.neg_some]
    rw [sub_eq_zero] at h₂
    subst y
    rfl


theorem swan_flex_x_distinct (x y z t : F) (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular z t)
    (he : Affine.Point.some x y h ≠ Affine.Point.some z t h')
    (hn : Affine.Point.some x y h ≠ -Affine.Point.some z t h') : x ≠ z := by
  intro e
  subst z
  exact (swan_point_x_eq W x y t h h').elim he hn

theorem swan_flex_axes (P Q : W.toAffine.Point) (hp : 3 • P = 0) (hq : 3 • Q = 0)
    (hp' : P ≠ 0) (hq' : Q ≠ 0) (he : P ≠ Q) (hn : P ≠ -Q) :
    let t : Fin 4 → W.toAffine.Point := ![P,Q,P+Q,P-Q]
    (∀ i, t i ≠ 0 ∧ 3 • t i = 0) ∧ ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ -t j := by
  have hp₁ : P + P = -P := by
    apply eq_neg_of_add_eq_zero_left
    rw [←two_nsmul,←succ_nsmul]
    exact hp
  have hq₁ : Q + Q = -Q := by
    apply eq_neg_of_add_eq_zero_left
    rw [←two_nsmul,←succ_nsmul]
    exact hq
  dsimp only
  constructor
  · intro i
    fin_cases i
    · exact ⟨hp',hp⟩
    · exact ⟨hq',hq⟩
    · exact ⟨fun e => hn (eq_neg_of_add_eq_zero_left e),by simp [hp,hq]⟩
    · exact ⟨fun e => he (sub_eq_zero.mp e),by change 3 • (P-Q) = 0; rw [nsmul_sub,hp,hq,sub_self]⟩
  · let t : Fin 4 → W.toAffine.Point := ![P,Q,P+Q,P-Q]
    have h (i j : Fin 4) (hij : i < j) : t i ≠ t j ∧ t i ≠ -t j := by
      fin_cases i <;> fin_cases j <;> try (exfalso; exact (by revert hij; decide))
      · exact ⟨he,hn⟩
      · change P ≠ P+Q ∧ P ≠ -(P+Q)
        refine ⟨fun e => hq' (by exact add_left_cancel (show P+Q=P+0 from e.symm.trans (add_zero P).symm)),?_⟩
        intro e
        apply he
        calc
          P = -(P+P) := by rw [hp₁,neg_neg]
          _ = Q := by rw [show P+P = -Q by nth_rw 1 [e]; abel,neg_neg]
      · change P ≠ P-Q ∧ P ≠ -(P-Q)
        refine ⟨fun e => hq' (by rw [show Q = P - (P-Q) by abel,←e,sub_self]),?_⟩
        intro e
        apply hn
        calc
          P = -(P+P) := by rw [hp₁,neg_neg]
          _ = -Q := by rw [show P+P = Q by nth_rw 1 [e]; abel]
      · change Q ≠ P+Q ∧ Q ≠ -(P+Q)
        refine ⟨fun e => hp' (by exact add_right_cancel (show P+Q=0+Q from e.symm.trans (zero_add Q).symm)),?_⟩
        intro e
        apply he
        calc
          P = -(Q+Q) := by rw [show Q+Q = -P by nth_rw 1 [e]; abel,neg_neg]
          _ = Q := by rw [hq₁,neg_neg]
      · change Q ≠ P-Q ∧ Q ≠ -(P-Q)
        refine ⟨?_,?_⟩
        · intro e
          apply hn
          rw [←hq₁]
          exact (sub_eq_iff_eq_add.mp e.symm)
        · intro e
          apply hp'
          have h' := congrArg Neg.neg e
          rw [neg_neg] at h'
          exact (show P = (P-Q)+Q by abel).trans (by rw [←h',neg_add_cancel])
      · change P+Q ≠ P-Q ∧ P+Q ≠ -(P-Q)
        refine ⟨?_,?_⟩
        · intro e
          apply hq'
          have h' : Q = -Q := add_left_cancel (e.trans (sub_eq_add_neg _ _))
          rw [←hq₁] at h'
          exact add_left_cancel (h'.symm.trans (add_zero _).symm)
        · intro e
          apply hp'
          have h' : P = -P := add_right_cancel (e.trans (by abel))
          rw [←hp₁] at h'
          exact add_left_cancel (h'.symm.trans (add_zero _).symm)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h₁|h₁
    · exact h i j h₁
    · obtain ⟨h₂,h₃⟩ := h j i h₁
      exact ⟨Ne.symm h₂,fun e => h₃ (by change t i = -t j at e; rw [e,neg_neg])⟩

end SelmerRank.HigherRecord
