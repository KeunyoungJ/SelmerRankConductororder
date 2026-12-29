import SelmerRank.HigherHilbertNontrivial
import SelmerRank.HigherKramerOddUnits

/-! An unramified nonsplit unit parameter at an odd place
has norm bit equal to valuation parity. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local notation "π" => finiteUnitsMap v (globalUniformizer v)

theorem kramer_odd_unramified_bit (h₂ : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (hd : ordPrime K v d = 0) (b : Fˣ) :
    normBit (finiteUnitsMap v d) b =
      (completionOrder v b.val : ZMod 2) * normBit (finiteUnitsMap v d) π := by
  let n := completionOrder v b.val
  let z := b * π^(-n)
  have hz : w z.val = 1 := by
    rw [show z = b * π^(-n) from rfl,Units.val_mul,map_mul,hilbert_uniformizer_value,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr b.ne_zero),←WithZero.exp_add]
    unfold n completionOrder
    simp
  have ha : w (finiteUnitsMap v d).val = 1 := by
    change w (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,hd,neg_zero,WithZero.exp_zero]
  have h := (normBit_eq_zero _ _).mpr (kramer_odd_unit_norm v h₂ _ _ ha hz)
  have he : b = z * π^n := by rw [show z = b * π^(-n) from rfl,mul_assoc,←_root_.zpow_add,neg_add_cancel,zpow_zero,mul_one]
  conv_lhs => rw [he,normBit_mul _ (local_norm_index_dvd v _),h,zero_add,normBit_zpow _ (local_norm_index_dvd v _)]

theorem kramer_odd_uniformizer (h₂ : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (hd : ordPrime K v d = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) :
    normBit (finiteUnitsMap v d) π = 1 := by
  have hs : squareClass (finiteUnitsMap v d) ≠ 1 := by
    intro hh
    obtain ⟨z,hz⟩ := (square_class_one _).mp hh
    exact h z.val (congrArg Units.val hz)
  obtain ⟨a,ha⟩ := finite_nonsplit_bit v d hs
  by_cases e : normBit (finiteUnitsMap v d) π = 0
  · rw [finiteHilbertBit,kramer_odd_unramified_bit v h₂ d hd,e,mul_zero] at ha
    exact (zero_ne_one ha).elim
  rw [normBit]
  exact ite_eq_right (fun he => e ((normBit_eq_zero _ _).mpr he))

end SelmerRank.HigherRecord


