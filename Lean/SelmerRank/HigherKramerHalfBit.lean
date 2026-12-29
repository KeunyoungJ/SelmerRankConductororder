import SelmerRank.HigherKramerUnitBit
import SelmerRank.HigherKramerHalfTest

/-! The nonsplit half condition gives the same sign criterion
as the split cases after the discriminant correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerHalfBitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_half_bit (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (B : F) (D : Fˣ) (hB : w B = 1)
    (hn : ∀ z : QuadraticField (finiteUnitsMap v d) h, z^2 ≠ algebraMap F _ D.val) :
    (if ∀ z : F, w z^2 ≤ w D.val →
      (∃ y : QuadraticField (finiteUnitsMap v d) h, y^2 = algebraMap F _ (B*(z^2-D.val))) →
      ∃ t : F, t^2 = z^2-D.val then (0:ZMod 2) else 1) =
    (if ∃ t : F, t^2 = -B then (1:ZMod 2) else 0) + normBit (finiteUnitsMap v d) (-D) := by
  rw [kramer_half_test v hv d he h B D.val hB hn]
  by_cases ho : (2:ℤ) ∣ completionOrder v D.val
  · have h₁ := kramer_even_discriminant_bit v hv d he D ho
      (fun z hz => hn (algebraMap F _ z) (by rw [←map_pow,hz]))
    rw [ite_eq_left ho,←neg_one_mul D,normBit_mul _ (hilbert_finite_index_dvd v d),h₁,←add_assoc,
      ←kramer_unit_sign v hv d he B hB]
    split <;> decide
  · have h₁ := kramer_odd_discriminant_bit v hv d he D ho
    rw [ite_eq_right ho,h₁,ite_eq_right (show ¬ ∃ t : F, D.val = (finiteUnitsMap v d).val*t^2 from by
      rintro ⟨t,ht⟩
      exact hn _ ((kramer_base_square v d h _).mpr (Or.inr ⟨t,ht⟩)).choose_spec)]
    split <;> decide

end SelmerRank.HigherRecord

