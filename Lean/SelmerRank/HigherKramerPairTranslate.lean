import SelmerRank.HigherKramerBaseProduct
import SelmerRank.HigherKramerUnitTranslate

/-! If the pair discriminant has even order and is nonsquare
in the quadratic field, a translate of the squares attains its
order and a nonsquare class. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPairTranslateChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_pair_translate (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (D : F) (hn : ∀ z : QuadraticField (finiteUnitsMap v d) h, z^2 ≠ algebraMap F _ D)
    (ho : (2:ℤ) ∣ completionOrder v D) :
    ∃ z : F, w z^2 ≤ w D ∧ ∀ y : QuadraticField (finiteUnitsMap v d) h,
      y^2 ≠ algebraMap F _ (z^2-D) := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  have hD : D ≠ 0 := fun e => hn 0 (by rw [e,map_zero,zero_pow (by decide)])
  have ha : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  obtain ⟨n,hn'⟩ := ho
  let u := (a^n).val
  have hu : u ≠ 0 := (a^n).ne_zero
  have hv' : w u^2 = w D := by
    rw [show u = (a^n).val from rfl,Units.val_zpow_eq_zpow_val,map_zpow₀,ha,
      ←WithZero.exp_zsmul,←WithZero.exp_nsmul,←WithZero.exp_log ((w).ne_zero_iff.mpr hD)]
    congr 1
    unfold completionOrder at hn'
    simp
    omega
  have hb : w (D/u^2) = 1 := by rw [map_div₀,map_pow,hv',div_self ((w).ne_zero_iff.mpr hD)]
  obtain ⟨b,hb',hnb⟩ := kramer_unit_translate v hv _ hb
  have hc : w b ≤ 1 := by
    have hm : w (b^2) ≤ 1 := by
      rw [show b^2 = b^2-D/u^2+D/u^2 by ring]
      exact ((w).map_add _ _).trans (max_le hb'.le hb.le)
    rw [map_pow] at hm
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le (hm.trans_eq (one_pow _).symm)
  refine ⟨b*u,by rw [map_mul,mul_pow,hv']; exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hc),?_⟩
  intro y hy
  apply kramer_odd_lift v d he h _ hb' hnb (y/i u)
  rw [div_pow,hy,←map_pow,←map_div₀]
  congr 1
  field_simp

end SelmerRank.HigherRecord

