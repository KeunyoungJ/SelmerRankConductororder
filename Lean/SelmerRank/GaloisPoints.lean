import SelmerRank.MordellWeil
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K : Type} [Field K]

abbrev GeometricPoints (W : WeierstrassCurve K) :=
  (W⁄(AlgebraicClosure K)).toAffine.Point

abbrev GaloisAut (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

def rationalPointMap (W : WeierstrassCurve K) :
    W.toAffine.Point →+ GeometricPoints W :=
  Affine.Point.baseChange (W' := W) K (AlgebraicClosure K)

theorem rationalPointMap_injective (W : WeierstrassCurve K) :
    Function.Injective (rationalPointMap W) :=
  Affine.Point.map_injective _

def galoisPointMap (W : WeierstrassCurve K) (σ : GaloisAut K) :
    GeometricPoints W →+ GeometricPoints W :=
  Affine.Point.map (W' := W) σ.toAlgHom

theorem galoisPointMap_one (W : WeierstrassCurve K) (P : GeometricPoints W) :
    galoisPointMap W 1 P = P :=
  Affine.Point.map_id P

theorem galoisPointMap_mul (W : WeierstrassCurve K)
    (σ τ : GaloisAut K) (P : GeometricPoints W) :
    galoisPointMap W (σ*τ) P = galoisPointMap W σ (galoisPointMap W τ P) := by
  exact (Affine.Point.map_map τ.toAlgHom σ.toAlgHom P).symm

theorem galoisPointMap_rational (W : WeierstrassCurve K) (σ : GaloisAut K)
    (P : W.toAffine.Point) : galoisPointMap W σ (rationalPointMap W P) = rationalPointMap W P :=
  Affine.Point.map_baseChange (W' := W) σ.toAlgHom P

/-- The fixed points of the absolute Galois action on geometric points are
exactly the rational Weierstrass points. -/
theorem rationalPointMap_range_iff_fixed [CharZero K]
    (W : WeierstrassCurve K) (P : GeometricPoints W) :
    P ∈ Set.range (rationalPointMap W) ↔ ∀ σ : GaloisAut K, galoisPointMap W σ P = P := by
  constructor
  · rintro ⟨Q,rfl⟩ σ
    exact galoisPointMap_rational W σ Q
  · intro hp
    cases P with
    | zero => exact ⟨0,map_zero _⟩
    | some x y hxy =>
      have hx (σ : GaloisAut K) : σ x = x :=
        (Affine.Point.some.inj (hp σ)).1
      have hy (σ : GaloisAut K) : σ y = y :=
        (Affine.Point.some.inj (hp σ)).2
      obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
      obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hy
      have hn : W.toAffine.Nonsingular a b := by
        apply (W.toAffine.baseChange_nonsingular
          (Algebra.ofId K (AlgebraicClosure K)).injective a b).mp
        simpa [ha,hb] using hxy
      refine ⟨Affine.Point.some a b hn,?_⟩
      change Affine.Point.some _ _ _ = Affine.Point.some x y hxy
      simp only [Affine.Point.some.injEq]
      exact ⟨ha,hb⟩

/-- The action on geometric points is continuous for the discrete point group
and the Krull topology. We express discreteness by local constancy. -/
theorem galoisPointMap_locallyConstant (W : WeierstrassCurve K) (P : GeometricPoints W) :
    IsLocallyConstant (fun σ : GaloisAut K => galoisPointMap W σ P) := by
  cases P with
  | zero =>
    exact IsLocallyConstant.of_constant _ fun σ τ => by
      change (galoisPointMap W σ) 0 = (galoisPointMap W τ) 0
      rw [map_zero,map_zero]
  | some x y hxy =>
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    let U : Set (GaloisAut K) :=
      (fun τ => σ⁻¹ * τ) ⁻¹'
        ((MulAction.stabilizer (GaloisAut K) x : Set (GaloisAut K)) ∩
          (MulAction.stabilizer (GaloisAut K) y : Set (GaloisAut K)))
    refine ⟨U, ?_, ?_, ?_⟩
    · exact ((stabilizer_isOpen_of_isIntegral x).inter (stabilizer_isOpen_of_isIntegral y)).preimage
        (continuous_const.mul continuous_id)
    · simp [U]
    · intro τ hτ
      have hx : (σ⁻¹ * τ) x = x := hτ.1
      have hy : (σ⁻¹ * τ) y = y := hτ.2
      have hxe : τ x = σ x := by
        simpa using congrArg σ hx
      have hye : τ y = σ y := by
        simpa using congrArg σ hy
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      simp only [Affine.Point.some.injEq]
      exact ⟨hxe,hye⟩

end SelmerRank
