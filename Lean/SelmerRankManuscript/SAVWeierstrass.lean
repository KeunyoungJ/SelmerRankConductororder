import SelmerRankManuscript.SAVProjective

/-! Coordinate checks for the application of Silverman, The Arithmetic of
Elliptic Curves, 2nd ed., III.2.3, III.3.1(c), III.3.6. -/
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord

variable {F : Type} [Field F] (W : WeierstrassCurve F)

/-- Every projective solution of the cubic is nonsingular when the
discriminant is nonzero. -/
theorem projective_equation_nonsingular [W.IsElliptic] (p : Fin 3 → F)
    (hp : p ≠ 0) (h : W.toProjective.Equation p) : W.toProjective.Nonsingular p := by
  by_cases hz : p 2 = 0
  · have hy := Projective.X_eq_zero_of_Z_eq_zero h hz
    rw [Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨h, Or.inr ?_⟩
    rw [hy, mul_zero, zero_mul, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero]
    exact pow_ne_zero _ (fun hy' => by
      have : p = 0 := by
        rw [← Projective.fin3_def p, hy, hy', hz]
        ext i
        fin_cases i <;> rfl
      exact hp this)
  · rw [Projective.nonsingular_of_Z_ne_zero hz]
    exact Affine.equation_iff_nonsingular.mp ((Projective.equation_of_Z_ne_zero hz).mp h)

/-- The projective point group has exactly the homogeneous classes of
nonzero solutions of the cubic as its underlying set. -/
theorem projective_equation_class [W.IsElliptic] (z : Projective.PointClass F) :
    (∃ P : W.toProjective.Point, P.point = z) ↔
      ∃ p : Fin 3 → F, p ≠ 0 ∧ W.toProjective.Equation p ∧ ⟦p⟧ = z := by
  constructor
  · rintro ⟨⟨h⟩, rfl⟩
    rename_i q
    induction q using Quotient.inductionOn with
    | _ p =>
      have hp := (Projective.nonsingularLift_iff p).mp h
      refine ⟨p, ?_, hp.1, rfl⟩
      intro hz
      subst p
      exact Projective.Y_ne_zero_of_Z_eq_zero hp rfl rfl
  · rintro ⟨p, hp, he, rfl⟩
    exact ⟨⟨(Projective.nonsingularLift_iff p).mpr
      (projective_equation_nonsingular W p hp he)⟩, rfl⟩

/-- The nonvertical formula for addition, with the intercept eliminated
using ν = y₁ - λx₁. -/
theorem projective_sum_coordinates {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h : ¬ (x₁ = x₂ ∧ y₁ = -y₂ - W.a₁*x₂ - W.a₃)) :
    let l := W.toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := l^2 + W.a₁*l - W.a₂ - x₁ - x₂
    let y₃ := -(l+W.a₁)*x₃ - (y₁-l*x₁) - W.a₃
    (Projective.Point.fromAffine (.some _ _ h₁) +
      Projective.Point.fromAffine (.some _ _ h₂)).point = ⟦![x₃,y₃,1]⟧ := by
  dsimp only
  change (((Projective.Point.toAffineAddEquiv W.toProjective).symm (.some _ _ h₁)) +
      ((Projective.Point.toAffineAddEquiv W.toProjective).symm (.some _ _ h₂))).point = _
  rw [← map_add, Affine.Point.add_some h]
  change (⟦![W.toAffine.addX _ _ _, W.toAffine.addY _ _ _ _, 1]⟧ : Projective.PointClass F) = _
  apply congrArg (fun y : F => (⟦![W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂), y, 1]⟧ :
    Projective.PointClass F))
  simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
  ring

/-- A vertical line gives the identity at infinity, including a vertical
tangent at a point of order two. -/
theorem projective_vertical_sum {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ + y₂ + W.a₁*x₂ + W.a₃ = 0) :
    (Projective.Point.fromAffine (.some _ _ h₁) +
      Projective.Point.fromAffine (.some _ _ h₂)).point = ⟦![0,1,0]⟧ := by
  change (((Projective.Point.toAffineAddEquiv W.toProjective).symm (.some _ _ h₁)) +
      ((Projective.Point.toAffineAddEquiv W.toProjective).symm (.some _ _ h₂))).point = _
  rw [← map_add, Affine.Point.add_of_Y_eq hx (show y₁ = W.toAffine.negY x₂ y₂ by
    unfold Affine.negY
    linear_combination hy), map_zero]
  rfl

theorem projective_tangent_slope (x y : F) (hy : y ≠ -y - W.a₁*x - W.a₃) :
    W.toAffine.slope x x y y =
      (3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y) / (2*y + W.a₁*x + W.a₃) := by
  rw [Affine.slope_of_Y_ne rfl hy, Affine.negY]
  congr 1
  ring

section CoordinateMap
variable [W.IsElliptic] {M : Type} (c : M → Projective.PointClass F)
    (hc : Function.Injective c)
    (hr : ∀ z, (∃ P, c P = z) ↔
      ∃ p : Fin 3 → F, p ≠ 0 ∧ W.toProjective.Equation p ∧ ⟦p⟧ = z)

include hc hr in
/-- The homogeneous coordinates of a scheme point determine a unique
projective point. This step uses no choice of a representative in each class. -/
theorem projective_equiv_from_coordinates :
    ∃ e : M ≃ W.toProjective.Point, ∀ P, (e P).point = c P := by
  have h (P : M) := (projective_equation_class W (c P)).mpr
    ((hr _).mp ⟨P,rfl⟩)
  choose f hf using h
  have hi : Function.Injective f := fun x y hxy => hc
    ((hf x).symm.trans ((congrArg Projective.Point.point hxy).trans (hf y)))
  have hs : Function.Surjective f := by
    intro Q
    obtain ⟨P,hP⟩ := (hr Q.point).mpr ((projective_equation_class W _).mp ⟨Q,rfl⟩)
    exact ⟨P,Projective.Point.ext ((hf P).trans hP)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

variable [AddCommGroup M]

include hc hr in
/-- For the group law comparison, normalized affine coordinates and the
identity are sufficient. The class of an arbitrary representative is
handled by the projective-to-affine equivalence. -/
theorem projective_add_equiv_from_coordinates
    (hzero : c 0 = ⟦![0,1,0]⟧)
    (hsum : ∀ (P Q : M) (x₁ x₂ y₁ y₂ : F),
      c P = ⟦![x₁,y₁,1]⟧ → c Q = ⟦![x₂,y₂,1]⟧ →
      if x₁ = x₂ ∧ y₁ + y₂ + W.a₁*x₂ + W.a₃ = 0 then
        c (P+Q) = ⟦![0,1,0]⟧
      else
        let l := W.toAffine.slope x₁ x₂ y₁ y₂
        let x₃ := l^2 + W.a₁*l - W.a₂ - x₁ - x₂
        let y₃ := -(l+W.a₁)*x₃ - (y₁-l*x₁) - W.a₃
        c (P+Q) = ⟦![x₃,y₃,1]⟧) :
    ∃ e : M ≃+ W.toProjective.Point, ∀ P, (e P).point = c P := by
  obtain ⟨e,he⟩ := projective_equiv_from_coordinates W c hc hr
  have hz : e 0 = 0 := Projective.Point.ext ((he 0).trans hzero)
  refine ⟨⟨e, ?_⟩, he⟩
  intro P Q
  change e (P+Q) = e P + e Q
  let t := Projective.Point.toAffineAddEquiv W.toProjective
  obtain ⟨p,hp⟩ := t.symm.surjective (e P)
  obtain ⟨q,hq⟩ := t.symm.surjective (e Q)
  cases p with
  | zero =>
    rw [← Affine.Point.zero_def, map_zero] at hp
    rw [← hz] at hp
    rw [← e.injective hp]
    rw [zero_add,hz,zero_add]
  | some x₁ y₁ h₁ =>
    cases q with
    | zero =>
      rw [← Affine.Point.zero_def, map_zero] at hq
      rw [← hz] at hq
      rw [← e.injective hq]
      rw [add_zero,hz,add_zero]
    | some x₂ y₂ h₂ =>
      apply Projective.Point.ext
      rw [he,← hp,← hq]
      have h := hsum P Q x₁ x₂ y₁ y₂ ((he P).symm.trans (congrArg Projective.Point.point hp.symm))
        ((he Q).symm.trans (congrArg Projective.Point.point hq.symm))
      split at h
      · rename_i hxy
        exact h.trans (projective_vertical_sum W h₁ h₂ hxy.1 hxy.2).symm
      · rename_i hxy
        exact h.trans (projective_sum_coordinates W h₁ h₂ (fun heq =>
          hxy ⟨heq.1,by rw [heq.2]; ring⟩)).symm

end CoordinateMap

end SelmerRank.HigherRecord
