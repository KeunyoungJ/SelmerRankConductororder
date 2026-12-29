import SelmerRank.LocalGoodModel

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localCurveGood_fix_division (hR : ReductionLawInput K) (A : AboveCompletion v)
    (M : WeierstrassCurve (LocalField v)) [M.IsElliptic]
    (h : ∃ C : VariableChange (LocalField v), HasGoodReduction (LocalIntegers v) (C • M))
    (σ : A.val.inertiaSubgroup (LocalField v)) {m : ℕ} (hm : (m : 𝓞 K) ∉ v.asIdeal)
    (Q : GeometricPoints M) (hQ : galoisPointMap M σ.val.val (m • Q) = m • Q) :
    galoisPointMap M σ.val.val Q = Q := by
  obtain ⟨C,hC⟩ := h
  let e := pointChangeOver M C (AlgebraicClosure (LocalField v))
  let R := e.symm Q
  have he : e R = Q := e.apply_symm_apply Q
  have hR' : galoisPointMap (C • M) σ.val.val (m • R) = m • R := by
    apply e.injective
    rw [show e (galoisPointMap (C • M) σ.val.val (m • R)) =
      galoisPointMap M σ.val.val (e (m • R)) from pointChangeOver_map M C σ.val.val.toAlgHom (m • R),
      map_nsmul,he,hQ]
  have hfix := goodLocal_fixes_division v hR A (C • M) hC σ hm R hR'
  rw [← he,← show e (galoisPointMap (C • M) σ.val.val R) =
    galoisPointMap M σ.val.val (e R) from pointChangeOver_map M C σ.val.val.toAlgHom R,hfix]

omit [NumberField K] in
theorem extensionGaloisMap_rational_local {F : Type} [Field F] [Algebra K F]
    (W : WeierstrassCurve K) (σ : GaloisAut F) (P : (W⁄F).toAffine.Point) :
    extensionGaloisMap W σ (extensionRationalMap W P) = extensionRationalMap W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    simp only [Affine.Point.some.injEq]
    exact ⟨σ.commutes x,σ.commutes y⟩

def geometricCompletionEquiv (W : WeierstrassCurve K) :
    ExtensionGeometricPoints (L := LocalField v) W ≃+ GeometricPoints (W⁄(LocalField v)) :=
  Affine.Point.equivOfEq (map_baseChange W (Algebra.ofId (LocalField v)
    (AlgebraicClosure (LocalField v)))).symm

theorem geometricCompletionEquiv_galois (W : WeierstrassCurve K)
    (σ : GaloisAut (LocalField v)) (Q : ExtensionGeometricPoints (L := LocalField v) W) :
    geometricCompletionEquiv v W (extensionGaloisMap W σ Q) =
      galoisPointMap (W⁄(LocalField v)) σ (geometricCompletionEquiv v W Q) := by
  cases Q with
  | zero => rfl
  | some x y h =>
    unfold geometricCompletionEquiv
    change (Affine.Point.equivOfEq _) (.some (σ x) (σ y) _) =
      galoisPointMap _ σ ((Affine.Point.equivOfEq _) (.some x y h))
    erw [Affine.Point.equivOfEq_some]

/-- The project's local division-fiber condition follows from actual
good-model reduction, prime-to-p torsion injection, and inertia equivariance.
The argument only needs m nonzero in the residue field. -/
theorem goodDivisionFibers_of_reductionLaw (hR : ReductionLawInput K) : GoodDivisionFibers K := by
  intro m _ _ v hm W hW hgood A σ Q P hQ
  let M := W⁄(LocalField v)
  let : W.IsElliptic := hW
  let : M.IsElliptic := (isElliptic_iff _).mpr (by
    change IsUnit (W.map (algebraMap K (LocalField v))).Δ
    rw [map_Δ]
    exact ((isElliptic_iff W).mp inferInstance).map _)
  let e := geometricCompletionEquiv v W
  have hfix : extensionGaloisMap W σ.val.val (m • Q) = m • Q := by
    rw [hQ,extensionGaloisMap_rational_local W]
  have hfix' : galoisPointMap M σ.val.val (m • e Q) = m • e Q := by
    rw [← map_nsmul,← geometricCompletionEquiv_galois v W σ.val.val (m • Q),hfix]
  have h := localCurveGood_fix_division v hR A M hgood σ hm (e Q) hfix'
  apply e.injective
  rw [geometricCompletionEquiv_galois]
  exact h

theorem actualDivisionFiberCondition (hC : LocalConductorInput K) (hR : ReductionLawInput K) :
    DivisionFiberCondition (actualConductorData hC) :=
  divisionFiberCondition_of_goodAt _ (goodAt_of_actualConductor_zero hC)
    (goodDivisionFibers_of_reductionLaw hR)

end SelmerRank
