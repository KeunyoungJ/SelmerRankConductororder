import SelmerRank.HigherKramerNorm
import SelmerRank.HigherHilbertExtension
import SelmerRank.ShortPointCoordinates

/-! A point of rational abscissa has norm in the doubling subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ x : F, x^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
variable (W : WeierstrassCurve F) [W.IsShortNF]

theorem kramer_rational_x (x : F) (y : L) (hxy : (W⁄L).toAffine.Nonsingular (i x) y) :
    ∃ B, ellipticNorm W (.some (i x) y hxy) = 2 • B := by
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let P := Affine.Point.some (i x) y hxy
  have he : y^2 = i (shortRhs W x) := by
    rw [shortPoint_equation V _ _ hxy]
    simp [shortRhs,V,WeierstrassCurve.baseChange]
  have hs : (σ y)^2 = y^2 := by rw [←map_pow,he,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hy|hy
  · obtain ⟨b,hb⟩ := hilbert_fixed_field d h σ hσ y hy
    have hn : W.toAffine.Nonsingular x b := (Affine.baseChange_nonsingular W.toAffine (Algebra.ofId F L).injective x b).mp
      (show V.toAffine.Nonsingular (i x) (i b) from hb.symm ▸ hxy)
    let B := Affine.Point.some x b hn
    have hB : finiteExtensionPointMap W B = P :=
      Affine.Point.some.injEq .. |>.mpr ⟨rfl,hb⟩
    refine ⟨B,?_⟩
    change ellipticNorm W P = 2 • B
    rw [←hB,ellipticNorm_of_base,quadraticField_finrank]
  refine ⟨0,finiteExtensionPointMap_injective («L»:=L) W ?_⟩
  rw [ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank d h),
    nsmul_zero,map_zero]
  have hneg : finiteExtensionGaloisMap W σ P = -P := by
    rw [show -P = Affine.Point.some (i x) (V.toAffine.negY (i x) y)
      (Affine.nonsingular_neg .. |>.mpr hxy) from rfl]
    exact Affine.Point.some.injEq .. |>.mpr ⟨σ.commutes x,hy.trans (shortPoint_negY V _ _).symm⟩
  change P + finiteExtensionGaloisMap W σ P = 0
  rw [hneg,add_neg_cancel]

end SelmerRank.HigherRecord

