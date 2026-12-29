import SelmerRank.GaloisCohomologyTransfer
import SelmerRank.QuadraticPointSplitting

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (p : Pair K)

local notation "L" => AlgebraicClosure K
local notation "s" => geometricSquareRoot d
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d

def geometricTwistChange : VariableChange L :=
  ⟨(Units.mk0 s (geometricSquareRoot_ne_zero d))⁻¹,0,0,0⟩

omit [NumberField K] in
theorem geometricTwistChange_eq :
    geometricTwistChange d • (W⁄L) = V⁄L := by
  have hr := geometricSquareRoot_sq d
  ext
  all_goals simp [geometricTwistChange,shortCurve,twistPair,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  · left
    rw [show s^4 = (s^2)^2 by ring,hr]
  · left
    rw [show s^6 = (s^2)^3 by ring,hr]

def geometricTwistEquiv : GeometricPoints V ≃+ GeometricPoints W := by
  let : (W⁄L).IsElliptic := by
    change ((shortCurve p).map (algebraMap K L)).IsElliptic
    infer_instance
  exact (Affine.Point.equivOfEq (geometricTwistChange_eq d p).symm).trans
    (Affine.Point.equivVariableChange (W⁄L) (geometricTwistChange d))

theorem geometricTwistEquiv_some {x y : L} (hn : (V⁄L).toAffine.Nonsingular x y) :
    ∃ hn' : (W⁄L).toAffine.Nonsingular (s⁻¹^2*x) (s⁻¹^3*y),
      geometricTwistEquiv d p (.some x y hn) = .some _ _ hn' := by
  let C := geometricTwistChange d
  let : (W⁄L).IsElliptic := by
    change ((shortCurve p).map (algebraMap K L)).IsElliptic
    infer_instance
  have h₀ : (C • (W⁄L)).toAffine.Nonsingular x y := (geometricTwistChange_eq d p).symm ▸ hn
  have hh := Affine.equation_iff_nonsingular.mp
    ((Affine.variableChange_equation (W⁄L).toAffine C x y).mpr (Affine.equation_iff_nonsingular.mpr h₀))
  have h₁ : (W⁄L).toAffine.Nonsingular (s⁻¹^2*x) (s⁻¹^3*y) := by
    simpa [C,geometricTwistChange] using hh
  refine ⟨h₁,?_⟩
  unfold geometricTwistEquiv
  erw [AddEquiv.trans_apply,Affine.Point.equivOfEq_some,Affine.Point.equivVariableChange_some,Affine.Point.some.injEq]
  simp [geometricTwistChange]

theorem geometricTwistEquiv_galois (σ : GaloisAut K) (P : GeometricPoints V) :
    geometricTwistEquiv d p (galoisEndAction V σ P) =
      QuadraticTransfer.signTwist χ (galoisEndAction W) σ (geometricTwistEquiv d p P) := by
  rw [QuadraticTransfer.signTwist_apply,galoisEndAction_apply,galoisEndAction_apply]
  cases P with
  | zero =>
    change geometricTwistEquiv d p (galoisPointMap V σ 0) =
      QuadraticTransfer.bitSign (QuadraticTransfer.bit χ σ) • galoisPointMap W σ (geometricTwistEquiv d p 0)
    simp only [map_zero,zsmul_zero]
  | some x y hx =>
    obtain ⟨hn,he⟩ := geometricTwistEquiv_some d p hx
    rw [he]
    change geometricTwistEquiv d p (.some (σ x) (σ y) _) =
      QuadraticTransfer.bitSign (QuadraticTransfer.bit χ σ) •
        Affine.Point.some (σ (s⁻¹^2*x)) (σ (s⁻¹^3*y)) _
    obtain ⟨_,hf⟩ := geometricTwistEquiv_some d p (by
      exact (Affine.baseChange_nonsingular (shortCurve (twistPair d p)).toAffine σ.toAlgHom.injective x y).mpr hx)
    change geometricTwistEquiv d p (.some (σ.toAlgHom x) (σ.toAlgHom y) _) =
      QuadraticTransfer.bitSign (QuadraticTransfer.bit χ σ) •
        Affine.Point.some (σ.toAlgHom (s⁻¹^2*x)) (σ.toAlgHom (s⁻¹^3*y)) _
    rw [hf]
    rcases geometricSquareRoot_galois d σ with hs|hs
    · have hb : QuadraticTransfer.bit χ σ = 0 := (quadraticGaloisBit_eq_zero d σ).mpr hs
      rw [hb,QuadraticTransfer.bitSign_zero,one_smul,Affine.Point.some.injEq]
      simp [map_mul,map_pow,map_inv₀,hs]
    · have hb : QuadraticTransfer.bit χ σ = 1 := quadraticGaloisBit_of_neg d σ hs
      rw [hb,QuadraticTransfer.bitSign_one,neg_one_smul,Affine.Point.neg_some,Affine.Point.some.injEq]
      simp [map_mul,map_pow,map_inv₀,hs,Affine.negY,shortCurve]
      try ring

end SelmerRank
