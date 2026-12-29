import SelmerRank.GeometricTwistAction
import SelmerRank.LocalQuadraticCharacter

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (d : Kˣ) (p : Pair K) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "s" => i (geometricSquareRoot d)
local notation "χ" => quadraticGaloisCharacter d
local notation "χl" => MonoidHom.comp (quadraticGaloisCharacter d) (restriction i)

def localTwistChange : VariableChange (AlgebraicClosure F) :=
  ⟨(Units.mk0 s (fun h => geometricSquareRoot_ne_zero d (i.injective (by simpa using h))))⁻¹,0,0,0⟩

omit [NumberField K] in
theorem localTwistChange_eq :
    localTwistChange d i • (W⁄(AlgebraicClosure F)) = V⁄(AlgebraicClosure F) := by
  have hr : s^2 = algebraMap K (AlgebraicClosure F) (d:K) := by
    rw [← map_pow,geometricSquareRoot_sq,i.commutes]
  ext
  all_goals simp [localTwistChange,shortCurve,twistPair,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  · left
    rw [show s^4 = (s^2)^2 by ring,hr]
  · left
    rw [show s^6 = (s^2)^3 by ring,hr]

def localTwistEquiv : ExtensionGeometricPoints (L:=F) V ≃+
    ExtensionGeometricPoints (L:=F) W := by
  let : (W⁄(AlgebraicClosure F)).IsElliptic := by
    change ((shortCurve p).map (algebraMap K _)).IsElliptic
    infer_instance
  exact (Affine.Point.equivOfEq (localTwistChange_eq d p i).symm).trans
    (Affine.Point.equivVariableChange (W⁄(AlgebraicClosure F)) (localTwistChange d i))

theorem localTwistEquiv_some {x y : AlgebraicClosure F}
    (hn : (V⁄(AlgebraicClosure F)).toAffine.Nonsingular x y) :
    ∃ hn' : (W⁄(AlgebraicClosure F)).toAffine.Nonsingular (s⁻¹^2*x) (s⁻¹^3*y),
      localTwistEquiv d p i (.some x y hn) = .some _ _ hn' := by
  let C := localTwistChange d i
  let : (W⁄(AlgebraicClosure F)).IsElliptic := by
    change ((shortCurve p).map (algebraMap K _)).IsElliptic
    infer_instance
  have h₀ : (C • (W⁄(AlgebraicClosure F))).toAffine.Nonsingular x y :=
    (localTwistChange_eq d p i).symm ▸ hn
  have hh := Affine.equation_iff_nonsingular.mp
    ((Affine.variableChange_equation (W⁄(AlgebraicClosure F)).toAffine C x y).mpr
      (Affine.equation_iff_nonsingular.mpr h₀))
  have h₁ : (W⁄(AlgebraicClosure F)).toAffine.Nonsingular (s⁻¹^2*x) (s⁻¹^3*y) := by
    simpa [C,localTwistChange] using hh
  refine ⟨h₁,?_⟩
  unfold localTwistEquiv
  erw [AddEquiv.trans_apply,Affine.Point.equivOfEq_some,Affine.Point.equivVariableChange_some,
    Affine.Point.some.injEq]
  simp [localTwistChange]

theorem localTwistEquiv_extension (P : GeometricPoints V) :
    localTwistEquiv d p i (extensionPointMap V i P) =
      extensionPointMap W i (geometricTwistEquiv d p P) := by
  cases P with
  | zero =>
    change localTwistEquiv d p i (extensionPointMap V i 0) = extensionPointMap W i (geometricTwistEquiv d p 0)
    simp only [map_zero]
  | some x y h =>
    obtain ⟨hn,hP⟩ := geometricTwistEquiv_some d p h
    rw [hP]
    obtain ⟨hn',hQ⟩ := localTwistEquiv_some d p i
      ((Affine.baseChange_nonsingular (shortCurve (twistPair d p)).toAffine i.injective x y).mpr h)
    change localTwistEquiv d p i (.some (i x) (i y) _) = _
    rw [hQ]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp [map_pow,map_mul,map_inv₀]

theorem localTwistEquiv_galois (σ : GaloisAut F) (P : ExtensionGeometricPoints (L:=F) V) :
    localTwistEquiv d p i (extensionGaloisMap V σ P) =
      bitSign (bit χl σ) • extensionGaloisMap W σ (localTwistEquiv d p i P) := by
  cases P with
  | zero =>
    change localTwistEquiv d p i (extensionGaloisMap V σ 0) = bitSign (bit χl σ) • extensionGaloisMap W σ (localTwistEquiv d p i 0)
    simp only [map_zero,zsmul_zero]
  | some x y h =>
    obtain ⟨hn,he⟩ := localTwistEquiv_some d p i h
    rw [he]
    obtain ⟨hn',hf⟩ := localTwistEquiv_some d p i
      ((Affine.baseChange_nonsingular (shortCurve (twistPair d p)).toAffine (σ.toAlgHom.restrictScalars K).injective x y).mpr h)
    change localTwistEquiv d p i (.some ((σ.toAlgHom.restrictScalars K) x) ((σ.toAlgHom.restrictScalars K) y) _) =
      bitSign (bit χl σ) • Affine.Point.some ((σ.toAlgHom.restrictScalars K) (s⁻¹^2*x)) ((σ.toAlgHom.restrictScalars K) (s⁻¹^3*y)) _
    rw [hf]
    rcases geometricSquareRoot_galois d (restriction i σ) with hs|hs
    · have hb : bit χl σ=0 := (quadraticGaloisBit_eq_zero d _).mpr hs
      have hs' := restriction_commutes i σ (geometricSquareRoot d)
      rw [hs] at hs'
      change i (geometricSquareRoot d) = (σ.toAlgHom.restrictScalars K) s at hs'
      rw [hb,bitSign_zero,one_smul,Affine.Point.some.injEq]
      simp [map_mul,map_pow,map_inv₀,← hs']
    · have hb : bit χl σ=1 := quadraticGaloisBit_of_neg d _ hs
      have hs' := restriction_commutes i σ (geometricSquareRoot d)
      rw [hs,map_neg] at hs'
      change -s = (σ.toAlgHom.restrictScalars K) s at hs'
      rw [hb,bitSign_one,neg_one_smul,Affine.Point.neg_some,Affine.Point.some.injEq]
      simp [map_mul,map_pow,map_inv₀,← hs',Affine.negY,shortCurve]
      try ring

end SelmerRank
