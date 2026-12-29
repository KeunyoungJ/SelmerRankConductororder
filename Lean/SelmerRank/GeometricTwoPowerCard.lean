import SelmerRank.GeometricTwoPowers

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsElliptic]

theorem twoTorsionCoordinate_surjective :
    Function.Surjective (twoTorsionCoordinate W) := by
  intro z
  cases z with
  | none => exact ⟨⟨0,by simp⟩,rfl⟩
  | some x =>
    have hx := (mem_roots (twoTorsionPolynomial_ne_zero W)).mp
      (Multiset.mem_toFinset.mp x.property)
    obtain ⟨y,hy,ht⟩ := (Affine.Point.isRoot_twoTorsionPolynomial_iff
      (inferInstance : NeZero (2:F)) W.Δ'.ne_zero x.val).mp hx
    refine ⟨⟨Affine.Point.some x.val y hy,(two_nsmul _).trans ht⟩,?_⟩
    congr

/-- Elliptic 2-torsion consists of the identity and one point above
each of the three distinct roots of the two-torsion polynomial. -/
theorem twoTorsion_card [IsAlgClosed F] : Nat.card {P : W.toAffine.Point // 2 • P=0}=4 := by
  let e := Equiv.ofBijective (twoTorsionCoordinate W)
    ⟨twoTorsionCoordinate_injective W,twoTorsionCoordinate_surjective W⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]
  have h := Cubic.card_roots_of_discr_ne_zero (P:=W.twoTorsionPolynomial) (φ:=RingHom.id F)
    (by norm_num [twoTorsionPolynomial])
    (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
    (twoTorsionPolynomial_discr_ne_zero W (by norm_num) (W.isElliptic_iff.mp inferInstance))
  have he : Cubic.map (RingHom.id F) W.twoTorsionPolynomial=W.twoTorsionPolynomial := by
    cases W.twoTorsionPolynomial
    rfl
  rw [he] at h
  change W.twoTorsionPolynomial.toPoly.roots.toFinset.card+1=4
  exact congrArg (fun n : ℕ => n+1) h

theorem geometricTwoTorsion_card : Nat.card (GeometricTorsion W 2)=4 := by
  let : (W⁄(AlgebraicClosure F)).IsElliptic := by
    change (W.map (algebraMap F (AlgebraicClosure F))).IsElliptic
    infer_instance
  exact twoTorsion_card (W⁄(AlgebraicClosure F))

/-- Actual geometric 2^a-torsion has exactly 4^a elements, independently
of any global geometric multiplication input. -/
theorem geometricTwoPower_card (a : ℕ) : Nat.card (GeometricTorsion W (2^a))=4^a := by
  induction a with
  | zero =>
    have h : Subsingleton (GeometricTorsion W (2^0)) := ⟨fun x y => Subtype.ext (by
      have hx := x.property
      have hy := y.property
      simpa using hx.trans hy.symm)⟩
    let : Nonempty (GeometricTorsion W (2^0)) := ⟨torsionZero W _⟩
    rw [Nat.card_unique,pow_zero]
  | succ a ih =>
    let f := primaryLayerDown (G:=GeometricPoints W) 2 a
    let : Finite (killedSubgroup (GeometricPoints W) (2^(a+1))) := geometricTwoPower_finite W _
    have hs : Function.Surjective f := by
      intro P
      obtain ⟨Q,hQ⟩ := geometricMultiplication_two W P.val
      refine ⟨⟨Q,?_⟩,Subtype.ext hQ⟩
      change 2^(a+1) • Q=0
      rw [pow_succ',mul_nsmul,hQ]
      exact P.property
    have he := AddSubgroup.card_ker_mul_card_of_surjective hs
    rw [Nat.card_congr (primaryLayerKernelEquiv (G:=GeometricPoints W) 2 a)] at he
    change Nat.card (GeometricTorsion W 2)*Nat.card (GeometricTorsion W (2^a))=
      Nat.card (GeometricTorsion W (2^(a+1))) at he
    rw [geometricTwoTorsion_card,ih,← pow_succ'] at he
    exact he.symm

end SelmerRank
