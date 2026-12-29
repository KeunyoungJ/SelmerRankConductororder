import SelmerRank.HigherHilbertNontrivial
import SelmerRank.HigherHilbertIndex

/-! For nonsplit unramified quadratic parameters at a tame place
the norm character is the parity of valuation. -/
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

theorem kramer_unramified_bit (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (hd : (2:ℤ) ∣ ordPrime K v d) (b : Fˣ) :
    normBit (finiteUnitsMap v d) b =
      (completionOrder v b.val : ZMod 2) * normBit (finiteUnitsMap v d) π := by
  let n := completionOrder v b.val
  let z := b * π^(-n)
  have hz : w z.val = 1 := by
    rw [show z = b * π^(-n) from rfl,Units.val_mul,map_mul,hilbert_uniformizer_value,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr b.ne_zero),←WithZero.exp_add]
    unfold n completionOrder
    simp
  have h := (normBit_eq_zero _ _).mpr (hilbert_even_unit v hv d hd _ hz)
  have ha : b = z * π^n := by rw [show z = b * π^(-n) from rfl,mul_assoc,←zpow_add,neg_add_cancel,zpow_zero,mul_one]
  conv_lhs => rw [ha,normBit_mul _ (local_norm_index_dvd v _),h,zero_add,normBit_zpow _ (local_norm_index_dvd v _)]

theorem kramer_unramified_uniformizer (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (hd : (2:ℤ) ∣ ordPrime K v d)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) :
    normBit (finiteUnitsMap v d) π = 1 := by
  have hs : squareClass (finiteUnitsMap v d) ≠ 1 := by
    intro hh
    obtain ⟨z,hz⟩ := (square_class_one _).mp hh
    exact h z.val (congrArg Units.val hz)
  obtain ⟨a,ha⟩ := finite_nonsplit_bit v d hs
  by_cases e : normBit (finiteUnitsMap v d) π = 0
  · rw [finiteHilbertBit,kramer_unramified_bit v hv d hd,e,mul_zero] at ha
    exact (zero_ne_one ha).elim
  rw [normBit]
  exact ite_eq_right (fun he => e ((normBit_eq_zero _ _).mpr he))

end SelmerRank.HigherRecord

