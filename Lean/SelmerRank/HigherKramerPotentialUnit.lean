import SelmerRank.HigherKramerPotentialReference

/-! In a ramified pair, the normalized unit controls the sign sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPotentialUnitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

local notation "π" => finiteUnitsMap v (globalUniformizer v)

theorem kramer_reference_unit (hS : PotentialSignInput R) (hI : IntegralJSignStability R)
    (H : TamePotentialReference R) (hv : 5 ≤ residueCharacteristic v)
    (W V : WeierstrassCurve F) (hd : W.Δ ≠ 0) (hV : V.Δ ≠ 0)
    (hg : 1 < w (W.c₄^3/W.Δ)) (hg' : 1 < w (V.c₄^3/V.Δ))
    (u : F) (hu : w u = 1) (s : F) (hs : s ≠ 0)
    (hw : -W.c₆/W.c₄ = u*s^2) (hv' : w (-V.c₆/V.c₄) = WithZero.exp (-1)) :
    R.bit v V + R.bit v W = if ∃ t : F, t^2 = -u then 1 else 0 := by
  obtain ⟨x,y,h₁,h₂,he,⟨z,hz⟩,h₃⟩ := H v hv
  let E := localShort x y
  let T := localShortTwist x y π
  obtain ⟨h₄,h₅,h₆⟩ := kramer_potential_twist v x y π h₁ h₂
  have hz' : z ≠ 0 := fun e => (w).ne_zero_iff.mp (he.trans_ne one_ne_zero)
    (by rw [←hz,e,zero_pow (by decide)])
  let e := Units.mk0 u ((w).ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  obtain ⟨h₇,h₈,h₉⟩ := kramer_potential_twist v x y e h₁ h₂
  have hW := kramer_reference_change v R hS hI hv x y h₁ h₂ _ h₇ h₈ e hu h₉
  have hWx := hS v _ W h₇ hd h₈ hg ⟨s/z,div_ne_zero hs hz',by
    rw [hw,h₉,←hz,div_pow]
    change u*s^2 = _ * (u*z^2)
    field_simp⟩
  rw [hWx] at hW
  have hU : w (-T.c₆/T.c₄) = WithZero.exp (-1) := by
    rw [show T = localShortTwist x y π from rfl,h₆,map_mul,he,mul_one]
    change w (algebraMap K F (globalUniformizer v).val) = _
    rw [localValuation_algebraMap_exp v (globalUniformizer v).ne_zero,coeffOrder_unit,globalUniformizer_order]
  have hT := kramer_potential_conductor v hC hv T h₄ h₅ 1 hU
  have hn : -T.c₆/T.c₄ ≠ 0 := (w).ne_zero_iff.mp (hU.trans_ne WithZero.exp_ne_zero)
  have hne : -V.c₆/V.c₄ ≠ 0 := (w).ne_zero_iff.mp (hv'.trans_ne WithZero.exp_ne_zero)
  let d := Units.mk0 ((-V.c₆/V.c₄)/(-T.c₆/T.c₄)) (div_ne_zero hne hn)
  have hd' : w d.val = 1 := by rw [show d.val = (-V.c₆/V.c₄)/(-T.c₆/T.c₄) from rfl,map_div₀,hv',hU,div_self WithZero.exp_ne_zero]
  have hV' := kramer_reference_change v R hS hI hv _ _ h₄ h₅ V hV hg' d hd' (by
    change _ = ((-V.c₆/V.c₄)/(-T.c₆/T.c₄)) * (-T.c₆/T.c₄)
    rw [div_mul_cancel₀ _ hn])
  have hE := kramer_potential_conductor v hC hv E h₁ h₂ 0 (by simpa using he)
  rw [Int.cast_zero,add_zero] at hE
  rw [Int.cast_one,bit_add_self] at hT
  rw [hE,one_mul,show e.val = u from rfl] at hW
  change R.bit v V + R.bit v T = (localConductorExponent v hC T : ZMod 2) * _ at hV'
  rw [hT,zero_mul] at hV'
  have he₀ := kramer_unit_sign v (kramer_tame_six v hv) (globalUniformizer v)
    (globalUniformizer_order v) (-u) (by rw [(w).map_neg,hu])
  rw [neg_neg] at he₀
  have hx : (if ∃ t : F, t^2=u then (0:ZMod 2) else 1) =
      1 + (if ∃ t : F, t^2=u then (1:ZMod 2) else 0) := by split <;> decide
  rw [hx] at hW
  change R.bit v T + R.bit v E = _ at h₃
  change R.bit v W + R.bit v E = _ at hW
  change R.bit v V + R.bit v T = _ at hV'
  conv_lhs => rw [←add_zero (R.bit v V + R.bit v W),←bit_add_self (R.bit v T + R.bit v E)]
  rw [show R.bit v V + R.bit v W + (R.bit v T + R.bit v E + (R.bit v T + R.bit v E)) =
    (R.bit v V + R.bit v T) + (R.bit v W + R.bit v E) + (R.bit v T + R.bit v E) by abel]
  rw [hV',hW,h₃,zero_add]
  rw [add_add_add_comm,bit_add_self,zero_add]
  exact he₀.symm
end SelmerRank.HigherRecord

