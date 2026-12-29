import SelmerRank.GeometricDoubling

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)

theorem twoTorsionPolynomial_degree : W.twoTorsionPolynomial.toPoly.natDegree=3 :=
  Cubic.natDegree_of_a_ne_zero (by norm_num [twoTorsionPolynomial])

theorem twoTorsionPolynomial_ne_zero : W.twoTorsionPolynomial.toPoly≠0 :=
  ne_zero_of_natDegree_gt (n:=0) (by rw [twoTorsionPolynomial_degree]; decide)

theorem twoTorsion_y_eq {x y : F} (h : W.toAffine.Nonsingular x y)
    (ht : 2 • (Affine.Point.some x y h : W.toAffine.Point)=0) :
    y=(-W.a₁*x-W.a₃)/2 := by
  have he := neg_eq_iff_add_eq_zero.mpr (show
    (Affine.Point.some x y h : W.toAffine.Point)+Affine.Point.some x y h=0 from
    (two_nsmul _).symm.trans ht)
  rw [Affine.Point.neg_some,Affine.Point.some.injEq] at he
  have hy := he.2
  change -y-W.a₁*x-W.a₃=y at hy
  apply (eq_div_iff (by norm_num : (2:F)≠0)).mpr
  linear_combination -hy

abbrev twoTorsionRoots := {x : F // x ∈ W.twoTorsionPolynomial.toPoly.roots.toFinset}

def twoTorsionCoordinate :
    {P : W.toAffine.Point // 2 • P=0} → Option (twoTorsionRoots W)
  | ⟨.zero,_⟩ => none
  | ⟨.some x _y h,ht⟩ => some ⟨x,Multiset.mem_toFinset.mpr
        ((mem_roots (twoTorsionPolynomial_ne_zero W)).mpr
          (Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h ((two_nsmul _).symm.trans ht)))⟩

theorem twoTorsionCoordinate_injective : Function.Injective (twoTorsionCoordinate W) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ he
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | some x y h => cases he
  | some x y h =>
    cases b with
    | zero => cases he
    | some u v hn =>
      have hx : x=u := congrArg Subtype.val (Option.some.inj he)
      have hy : y=v := by rw [twoTorsion_y_eq W h ha,twoTorsion_y_eq W hn hb,hx]
      apply Subtype.ext
      exact Affine.Point.some.injEq .. |>.mpr ⟨hx,hy⟩

theorem twoTorsion_finite : Finite {P : W.toAffine.Point // 2 • P=0} :=
  Finite.of_injective _ (twoTorsionCoordinate_injective W)

theorem twoTorsion_card_le : Nat.card {P : W.toAffine.Point // 2 • P=0} ≤ 4 := by
  have h := Nat.card_le_card_of_injective _ (twoTorsionCoordinate_injective W)
  rw [Nat.card_eq_fintype_card (α:=Option (twoTorsionRoots W)), Fintype.card_option] at h
  have h₁ : Fintype.card (twoTorsionRoots W) ≤ 3 := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (by simpa [twoTorsionPolynomial_degree] using card_roots' W.twoTorsionPolynomial.toPoly)
  omega

theorem geometricTwoTorsion_finite : Finite (GeometricTorsion W 2) :=
  twoTorsion_finite (W⁄(AlgebraicClosure F))

theorem geometricTwoTorsion_card_le : Nat.card (GeometricTorsion W 2) ≤ 4 :=
  twoTorsion_card_le (W⁄(AlgebraicClosure F))

theorem divisionPoint_two [W.IsElliptic] : DivisionPointInput W 2 := by
  let : (W⁄(AlgebraicClosure F)).IsElliptic := by
    change (W.map (algebraMap F (AlgebraicClosure F))).IsElliptic
    infer_instance
  exact fun P => geometric_doubling_surjective (W⁄(AlgebraicClosure F)) (rationalPointMap W P)

theorem geometricMultiplication_two [W.IsElliptic] :
    ∀ P : GeometricPoints W, ∃ Q, 2 • Q = P := by
  let : (W⁄(AlgebraicClosure F)).IsElliptic := by
    change (W.map (algebraMap F (AlgebraicClosure F))).IsElliptic
    infer_instance
  exact geometric_doubling_surjective (W⁄(AlgebraicClosure F))

end SelmerRank
