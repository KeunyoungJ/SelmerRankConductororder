import SelmerRank.RestrictionFiniteQuotient

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    (W : WeierstrassCurve F)

omit [CharZero F] in
theorem twoTorsionPolynomial_baseChange :
    (W⁄E).twoTorsionPolynomial.toPoly =
      W.twoTorsionPolynomial.toPoly.map (algebraMap F E) := by
  change (W.map (algebraMap F E)).twoTorsionPolynomial.toPoly = _
  simp only [twoTorsionPolynomial,Cubic.toPoly,map_b₂,map_b₄,map_b₆,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    map_ofNat,map_mul]
  norm_num

/-- If the two-torsion polynomial splits in an extension, its absolute
Galois group fixes every geometric two-torsion point. -/
theorem splitTwoTorsion_restriction_fixed
    (e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E)
    (hs : (W.twoTorsionPolynomial.toPoly.map (algebraMap F E)).Splits)
    (σ : GaloisAut E) (P : TwoTorsionGroup W) :
    galoisPointMap W (restriction e.toAlgHom σ) P.val=P.val := by
  let τ := restriction e.toAlgHom σ
  let V := W⁄(AlgebraicClosure F)
  let f := W.twoTorsionPolynomial.toPoly
  have hτ (x : E) : τ (extensionIntoGeometricField e x)=extensionIntoGeometricField e x :=
    (restriction_range_iff_fixed e τ).mp ⟨σ,rfl⟩ x
  obtain ⟨Q,hQ⟩ := P
  change galoisPointMap W τ Q=Q
  cases Q with
  | zero => exact map_zero _
  | some x y hxy =>
    have hroot := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hxy
      ((two_nsmul _).symm.trans hQ)
    change V.twoTorsionPolynomial.toPoly.IsRoot x at hroot
    have hx : x ∈ f.rootSet (AlgebraicClosure F) := by
      apply (mem_rootSet_of_ne (twoTorsionPolynomial_ne_zero W)).mpr
      rw [← eval_map_algebraMap,← twoTorsionPolynomial_baseChange W]
      exact hroot
    have him := hs.image_rootSet (extensionIntoGeometricField e)
    have hx' : x ∈ extensionIntoGeometricField e '' f.rootSet E := him.symm ▸ hx
    obtain ⟨u,hu,hux⟩ := hx'
    have hxf : τ x=x := by rw [← hux,hτ]
    have hy := twoTorsion_y_eq V hxy hQ
    have hyf : τ y=y := by
      rw [hy]
      change τ.toRingEquiv ((-V.a₁*x-V.a₃)/2)=_
      rw [map_div₀,map_sub,map_mul,map_neg,map_ofNat]
      change (-τ (algebraMap F (AlgebraicClosure F) W.a₁)*τ x-
        τ (algebraMap F (AlgebraicClosure F) W.a₃))/2 =
          (-algebraMap F (AlgebraicClosure F) W.a₁*x-algebraMap F (AlgebraicClosure F) W.a₃)/2
      rw [τ.commutes,τ.commutes,hxf]
    change (Affine.Point.some (τ x) (τ y) _) = Affine.Point.some x y hxy
    exact Affine.Point.some.injEq .. |>.mpr ⟨hxf,hyf⟩

/-- Local H¹(F,E[2]) is finite as soon as the splitting extension has
a finite square-class group. -/
theorem twoH1_finite_of_splittingExtension [FiniteDimensional F E]
    [Finite (SquareClasses E)]
    (hs : (W.twoTorsionPolynomial.toPoly.map (algebraMap F E)).Splits) :
    Finite (TorsionH1 W 2) := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E := (IsAlgClosure.equivOfAlgebraic F E _ _).symm
  let : Finite (GaloisAut F ⧸ (restriction e.toAlgHom).range) := restriction_quotient_finite e
  exact twoH1_finite_of_restriction W (restriction e.toAlgHom)
    (splitTwoTorsion_restriction_fixed W e hs) (restriction_continuous e.toAlgHom)

end SelmerRank
