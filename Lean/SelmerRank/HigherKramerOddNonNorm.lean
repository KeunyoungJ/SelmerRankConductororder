import SelmerRank.HigherKramerNormPoint
import SelmerRank.HigherHilbertOdd

/-! At a ramified odd place an affine point with nonsquare
unit difference to a rational root is outside the norm image. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddNonNormChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_non_norm (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ¬ (2:ℤ) ∣ ordPrime K v d) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] (r : F) (hr : shortRhs W r = 0)
    (x y : F) (hxy : W.toAffine.Nonsingular x y)
    (hu : w (x-r) = 1) (hn : ∀ z : F, z^2 ≠ x-r) :
    Affine.Point.some x y hxy ∉ (ellipticNorm (L:=QuadraticField (finiteUnitsMap v d) h) W).range := by
  have hx : x ≠ r := by
    intro e
    rw [e,sub_self,map_zero] at hu
    exact zero_ne_one hu
  rintro ⟨P,hP⟩
  have hh := kramer_norm_point _ h W r hr x y hxy hx P hP
  let a := Units.mk0 (x-r) (sub_ne_zero.mpr hx)
  let b : LocalIntegers v := ⟨x-r,hu.le⟩
  have hs := hilbert_odd_unit v d he a hu hh
  have hb : localValuation v b.val = 1 := hu
  obtain ⟨z,hz⟩ := local_residue_square_lift v hv b
    ((localResidue_nonzero_iff_valuation_one v b).mpr hb) hs
  exact hn z hz

end SelmerRank.HigherRecord

