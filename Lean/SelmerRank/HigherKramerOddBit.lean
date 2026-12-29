import SelmerRank.HigherHilbertBilinear
import SelmerRank.HigherHilbertOdd
import SelmerRank.LocalRootTests

/-! At odd order the Hilbert bit of the negative discriminant
factor is the nonsquare bit after dividing by the ramified parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddBitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_discriminant_bit (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (D : Fˣ)
    (ho : ¬ (2:ℤ) ∣ completionOrder v D.val) :
    normBit (finiteUnitsMap v d) (-D) =
      if ∃ t : F, D.val = (finiteUnitsMap v d).val*t^2 then 0 else 1 := by
  let a := finiteUnitsMap v d
  have ha : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  obtain ⟨n,hn⟩ : ∃ n : ℤ, completionOrder v D.val = 2*n+1 := by
    exact ⟨completionOrder v D.val / 2,by omega⟩
  let B := D/a/(a^n)^2
  have hb : w B.val = 1 := by
    unfold B
    rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val,map_div₀,map_div₀,map_pow,map_zpow₀,ha,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr D.ne_zero),←WithZero.exp_zsmul,
      ←WithZero.exp_nsmul,←WithZero.exp_sub,←WithZero.exp_sub,←WithZero.exp_zero]
    congr 1
    unfold completionOrder at hn
    simp
    omega
  have ht : -D = -a * B * (a^n)^2 := by unfold B; rw [mul_assoc,div_mul_cancel,neg_mul,mul_div_cancel]
  have hz : -a ∈ quadraticNorms a := ⟨0,1,by simp⟩
  rw [ht,normBit_mul_square_right _ (hilbert_finite_index_dvd v d),normBit_mul _ (hilbert_finite_index_dvd v d),
    (normBit_eq_zero _ _).mpr hz,zero_add,normBit]
  have hmem : B ∈ quadraticNorms a ↔ ∃ t : F, D.val = a.val*t^2 := by
    constructor
    · intro hx
      have h₁ := hilbert_odd_unit v d (by rw [he]; decide) B hb hx
      let b : LocalIntegers v := ⟨B.val,hb.le⟩
      obtain ⟨z,hz'⟩ := local_residue_square_lift v hv b
        ((localResidue_nonzero_iff_valuation_one v b).mpr hb) h₁
      change z^2 = B.val at hz'
      refine ⟨z*(a^n).val,?_⟩
      rw [mul_pow,hz',←Units.val_pow_eq_pow_val,←Units.val_mul,show B*(a^n)^2 = D/a from div_mul_cancel _ _,
        Units.val_div_eq_div_val,mul_div_cancel₀ _ a.ne_zero]
    · rintro ⟨t,ht'⟩
      refine ⟨t/(a^n).val,0,?_⟩
      rw [zero_pow (by decide),mul_zero,sub_zero,div_pow,←Units.val_pow_eq_pow_val]
      unfold B
      rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val,ht',mul_div_cancel_left₀ _ a.ne_zero]
  rw [hmem]

end SelmerRank.HigherRecord

