import SelmerRank.QuadraticCharacterClasses
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank

section Doubling

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (W : WeierstrassCurve F)
    [W.IsElliptic]

/-- The degree-four numerator for a prescribed x-coordinate of a double. -/
def duplicationEquation (x : F) : F[X] :=
  X^4-C W.b₄*X^2-C (2*W.b₆)*X-C W.b₈-C x*W.twoTorsionPolynomial.toPoly

omit [IsAlgClosed F] [W.IsElliptic] in
theorem duplicationEquation_degree (x : F) : (duplicationEquation W x).natDegree=4 := by
  have hpoly : W.twoTorsionPolynomial.toPoly.natDegree=3 := Cubic.natDegree_of_a_ne_zero (by norm_num [twoTorsionPolynomial])
  have h₁ : (C W.b₄*X^2 : F[X]).natDegree ≤ 2 := by
    have h := natDegree_mul_le (p:=C W.b₄) (q:=X^2)
    rw [natDegree_C,natDegree_X_pow,zero_add] at h
    exact h
  have h₂ : (C (2*W.b₆)*X : F[X]).natDegree ≤ 1 := by
    have h := natDegree_mul_le (p:=C (2*W.b₆)) (q:=X)
    rw [natDegree_C,natDegree_X,zero_add] at h
    exact h
  have h₃ : (C W.b₈).natDegree=0 := natDegree_C _
  have h₄ : (C x*W.twoTorsionPolynomial.toPoly).natDegree ≤ 3 := by
    simpa [natDegree_C,hpoly] using natDegree_mul_le (p:=C x) (q:=W.twoTorsionPolynomial.toPoly)
  have ha : (X^4-C W.b₄*X^2 : F[X]).natDegree=4 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have hb : (X^4-C W.b₄*X^2-C (2*W.b₆)*X : F[X]).natDegree=4 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [ha]; omega),ha]
  have hc : (X^4-C W.b₄*X^2-C (2*W.b₆)*X-C W.b₈ : F[X]).natDegree=4 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hb]; omega),hb]
  unfold duplicationEquation
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hc]; omega),hc]

omit [CharZero F] in
/-- Every x-coordinate admits an affine lift to the smooth Weierstrass curve. -/
theorem point_over_x (x : F) :
    ∃ y, W.toAffine.Nonsingular x y := by
  let f : F[X] := X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have hf : f.natDegree=2 := by
    dsimp [f]
    have he : (C (W.a₁*x+W.a₃)*X : F[X]).natDegree ≤ 1 :=
      by
        have h := natDegree_mul_le (p:=C (W.a₁*x+W.a₃)) (q:=X)
        rw [natDegree_C,natDegree_X,zero_add] at h
        exact h
    have he' : (X^2+C (W.a₁*x+W.a₃)*X : F[X]).natDegree=2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),natDegree_X_pow]
    have hlt : (C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)).natDegree <
        (X^2+C (W.a₁*x+W.a₃)*X : F[X]).natDegree := by rw [natDegree_C,he']; decide
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt,he']
  have hf₀ : f≠0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hf]; decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree hf₀,hf]; decide)
  refine ⟨y,Affine.equation_iff_nonsingular.mp ?_⟩
  apply (Affine.equation_iff _ _).mpr
  rw [IsRoot.def] at hy
  simp only [f,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X] at hy
  change y^2+W.a₁*x*y+W.a₃*y=x^3+W.a₂*x^2+W.a₄*x+W.a₆
  linear_combination hy

/-- Multiplication by two is surjective on the actual point group over
an algebraically closed field of characteristic zero. -/
theorem geometric_doubling_surjective : Function.Surjective
    (nsmulAddMonoidHom (α:=W.toAffine.Point) 2) := by
  intro P
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hxy =>
    let f := duplicationEquation W x
    have hf := duplicationEquation_degree W x
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_root f (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by change 0<(duplicationEquation W x).natDegree; rw [hf]; decide)),hf]
      decide)
    obtain ⟨v,hv⟩ := point_over_x W u
    rw [IsRoot.def] at hu
    have he : u^4-W.b₄*u^2-2*W.b₆*u-W.b₈ =
        x*(4*u^3+W.b₂*u^2+2*W.b₄*u+W.b₆) := by
      apply sub_eq_zero.mp
      simpa [f,duplicationEquation,eval_toPoly_twoTorsionPolynomial,mul_assoc] using hu
    have hd : 4*u^3+W.b₂*u^2+2*W.b₄*u+W.b₆≠0 := by
      rcases Affine.den_duplication_ne_zero_or_num_duplication_ne_zero hv with hd|hn
      · exact hd
      · intro hz
        apply hn
        rw [he,hz,mul_zero]
    have hv' : v≠W.toAffine.negY u v :=
      (Affine.den_duplication_eq_zero_iff hv.1).not.mp hd
    let Q : W.toAffine.Point := .some u v hv
    have hX : W.toAffine.addX u u (W.toAffine.slope u u v v)=x := by
      rw [Affine.addX_self_of_Y_ne hv.1 hv',he,mul_div_cancel_right₀ _ hd]
    let z := W.toAffine.addY u u v (W.toAffine.slope u u v v)
    have hz : W.toAffine.Nonsingular x z := by
      simpa only [hX] using Affine.nonsingular_add hv hv (fun hh => hv' hh.2)
    have hQ : 2 • Q = Affine.Point.some x z hz := by
      rw [two_nsmul]
      dsimp [Q]
      rw [Affine.Point.add_self_of_Y_ne hv']
      exact Affine.Point.some.injEq .. |>.mpr ⟨hX,rfl⟩
    have hz' := (Affine.equation_iff _ _).mp hz.1
    have hy' := (Affine.equation_iff _ _).mp hxy.1
    have hprod : (z-y)*(z-W.toAffine.negY x y)=0 := by
      simp only [Affine.negY]
      linear_combination hz'-hy'
    rcases mul_eq_zero.mp hprod with he|he
    · refine ⟨Q,?_⟩
      change 2 • Q=_
      rw [hQ]
      exact Affine.Point.some.injEq .. |>.mpr ⟨rfl,sub_eq_zero.mp he⟩
    · refine ⟨-Q,?_⟩
      change 2 • (-Q)=_
      rw [smul_neg,hQ,Affine.Point.neg_some]
      apply Affine.Point.some.injEq .. |>.mpr
      refine ⟨rfl,?_⟩
      rw [sub_eq_zero.mp he,Affine.negY_negY]

end Doubling

end SelmerRank
