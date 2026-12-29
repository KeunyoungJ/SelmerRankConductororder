import SelmerRank.HigherKramerEvenBit

/-! On units the Hilbert bit against a ramified quadratic
parameter records the nonsquare class. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerUnitBitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_unit_bit (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (x : Fˣ) (hx : w x.val = 1) :
    normBit (finiteUnitsMap v d) x = if ∃ y : F, y^2 = x.val then 0 else 1 := by
  by_cases h : ∃ y : F, y^2 = x.val
  · rw [ite_eq_left h,normBit_eq_zero]
    obtain ⟨y,hy⟩ := h
    exact ⟨y,0,by rw [hy,zero_pow (by decide),mul_zero,sub_zero]⟩
  push Not at h
  rw [ite_eq_right (not_exists.mpr h)]
  exact kramer_even_discriminant_bit v hv d he x (by rw [completionOrder,hx,WithZero.log_one]; decide) h

theorem kramer_unit_sign (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (B : F) (hB : w B = 1) :
    (if ∃ t : F, t^2 = B then (1:ZMod 2) else 0) =
      (if ∃ t : F, t^2 = -B then (1:ZMod 2) else 0) + normBit (finiteUnitsMap v d) (-1) := by
  let x := Units.mk0 B ((w).ne_zero_iff.mp (hB.trans_ne one_ne_zero))
  have h₁ := normBit_mul _ (hilbert_finite_index_dvd v d) (-1) x
  rw [kramer_unit_bit v hv d he (-1*x) (by rw [Units.val_mul,Units.val_neg,Units.val_one,neg_mul,one_mul,(w).map_neg]; exact hB),
    kramer_unit_bit v hv d he (-1) (by rw [Units.val_neg,Units.val_one,(w).map_neg,map_one]),
    kramer_unit_bit v hv d he x hB,Units.val_mul,Units.val_neg,Units.val_one,neg_mul,one_mul] at h₁
  change (if ∃ y : F, y^2 = -B then (0:ZMod 2) else 1) =
    (if ∃ y : F, y^2 = -(1:F) then (0:ZMod 2) else 1) +
      (if ∃ y : F, y^2 = B then (0:ZMod 2) else 1) at h₁
  rw [kramer_unit_bit v hv d he (-1) (by rw [Units.val_neg,Units.val_one,(w).map_neg,map_one]),
    Units.val_neg,Units.val_one]
  have ht (p : Prop) [Decidable p] : (if p then (1:ZMod 2) else 0) = 1+(if p then 0 else 1) := by
    split <;> decide
  rw [ht,ht,h₁]
  let u := if ∃ y : F, y^2 = -(1:F) then (0:ZMod 2) else 1
  let v' := if ∃ y : F, y^2 = B then (0:ZMod 2) else 1
  change 1+v' = 1+(u+v')+u
  rw [add_assoc,add_right_comm u v' u,bit_add_self,zero_add]

end SelmerRank.HigherRecord

