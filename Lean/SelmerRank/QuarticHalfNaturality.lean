import SelmerRank.QuarticHalfProjective

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint
variable {F M : Type} [Field F] [Field M] [CharZero F] [CharZero M]
variable (W : WeierstrassCurve F) (V : WeierstrassCurve M) [W.IsShortNF] [V.IsShortNF]
    [W.IsElliptic] [V.IsElliptic]

theorem halfGL_map_some (φ : F →+* M) (hA : φ W.a₄=V.a₄)
    {x y : F} (h : W.toAffine.Nonsingular x y) (h' : V.toAffine.Nonsingular (φ x) (φ y)) :
    GeneralLinearGroup.map φ (halfGL W (.some x y h)) = halfGL V (.some (φ x) (φ y) h') := by
  by_cases hy : y=0
  · subst y
    simp only [map_zero,halfGL,dite_eq_left]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rootGL,quarticRootTranslation,GeneralLinearGroup.map_apply,hA,map_ofNat]
  · have hy' : φ y ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hy
    simp only [halfGL,dite_eq_right hy,dite_eq_right hy']
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.map_apply,QuarticHalf.pointMatrix,QuarticHalf.transporter,
        shortTangentNumerator,hA,map_div₀,map_ofNat]

end SelmerRank.QuarticPoint

namespace SelmerRank
variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
variable {F : Type} [Field F] [Algebra K F]

instance shortNF_baseChange : (W⁄F).IsShortNF where
  a₁ := by simp [WeierstrassCurve.baseChange]
  a₂ := by simp [WeierstrassCurve.baseChange]
  a₃ := by simp [WeierstrassCurve.baseChange]

instance elliptic_baseChange [W.IsElliptic] : (W⁄F).IsElliptic := by
  change (W.map (algebraMap K F)).IsElliptic
  infer_instance

namespace QuarticPoint
variable {M : Type} [Field M] [Algebra K M] [CharZero F] [CharZero M] [W.IsElliptic]

theorem halfPGL_map (φ : F →ₐ[K] M) (Q : (W⁄F).toAffine.Point) :
    ProjGenLinGroup.map φ.toRingHom (halfPGL (W⁄F) Q) =
      halfPGL (W⁄M) (Affine.Point.map (W' := W) φ Q) := by
  cases Q with
  | zero =>
    change ProjGenLinGroup.map φ.toRingHom (halfPGL (W⁄F) 0) =
      halfPGL (W⁄M) (Affine.Point.map (W' := W) φ 0)
    rw [map_zero]
    simp [halfPGL,halfGL]
  | some x y h =>
    rw [Affine.Point.map_some,halfPGL,halfPGL,ProjGenLinGroup.map_mk]
    congr 1
    apply halfGL_map_some
    exact φ.commutes W.a₄

theorem rho_map (φ : F →ₐ[K] M) (Q : Torsion (W⁄F)) :
    ProjGenLinGroup.map φ.toRingHom (rho (W⁄F) Q) =
      rho (W⁄M) ⟨Affine.Point.map (W' := W) φ Q.val,by rw [←map_nsmul,Q.property,map_zero]⟩ := by
  rw [←halfPGL_torsion,←halfPGL_torsion,halfPGL_map]

omit [W.IsShortNF] [W.IsElliptic] in
theorem pointModel_map (φ : F →ₐ[K] M) (P : (W⁄F).toAffine.Point) :
    (pointModel (W⁄F) P).map φ.toRingHom =
      pointModel (W⁄M) (Affine.Point.map (W' := W) φ P) := by
  cases P with
  | zero =>
    change (pointModel (W⁄F) 0).map φ.toRingHom = pointModel (W⁄M) (Affine.Point.map (W' := W) φ 0)
    rw [map_zero]
    change (canonical (W⁄F)).map φ.toRingHom = canonical (W⁄M)
    rw [canonical,canonical,trivialQuartic_map]
    change trivialQuartic (φ (algebraMap K F W.a₄)) (φ (algebraMap K F W.a₆)) = _
    rw [φ.commutes,φ.commutes]
    rfl
  | some x y h =>
    rw [Affine.Point.map_some,pointModel,pointModel]
    simp [pointQuartic,BinaryQuartic.map,map_mul,map_pow,map_neg,map_sub,map_ofNat,φ.commutes]

end QuarticPoint
end SelmerRank
