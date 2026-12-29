import SelmerRank.HigherHilbertBilinear
import SelmerRank.HigherHilbertOdd
import SelmerRank.LocalRootTests

/-! A nonsquare of even order has nontrivial Hilbert bit
against a ramified quadratic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerEvenBitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_even_discriminant_bit (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (D : Fˣ)
    (ho : (2:ℤ) ∣ completionOrder v D.val) (hn : ∀ t : F, t^2 ≠ D.val) :
    normBit (finiteUnitsMap v d) D = 1 := by
  let a := finiteUnitsMap v d
  have ha : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  obtain ⟨n,hn'⟩ := ho
  let B := D/(a^n)^2
  have hb : w B.val = 1 := by
    unfold B
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val,map_div₀,map_pow,map_zpow₀,ha,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr D.ne_zero),←WithZero.exp_zsmul,
      ←WithZero.exp_nsmul,←WithZero.exp_sub,←WithZero.exp_zero]
    congr 1
    unfold completionOrder at hn'
    simp
    omega
  rw [show D = B*(a^n)^2 from (div_mul_cancel _ _).symm,
    normBit_mul_square_right _ (hilbert_finite_index_dvd v d),normBit,ite_eq_right]
  intro hx
  have h₁ := hilbert_odd_unit v d (by rw [he]; decide) B hb hx
  let b : LocalIntegers v := ⟨B.val,hb.le⟩
  obtain ⟨z,hz⟩ := local_residue_square_lift v hv b
    ((localResidue_nonzero_iff_valuation_one v b).mpr hb) h₁
  change z^2 = B.val at hz
  apply hn (z*(a^n).val)
  rw [mul_pow,hz,←Units.val_pow_eq_pow_val,←Units.val_mul,show B*(a^n)^2 = D from div_mul_cancel _ _]

end SelmerRank.HigherRecord

