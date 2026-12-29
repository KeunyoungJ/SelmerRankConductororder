import SelmerRank.HigherKramerPotentialTwist
import SelmerRank.HigherKramerUniformizer
import SelmerRank.HigherKramerUnitBit
import SelmerRank.HigherKramerGood
import SelmerRank.HigherKramerUnramifiedBit

/-! Comparison with a single split reference in each tame completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPotentialReferenceChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

local notation "π" => finiteUnitsMap v (globalUniformizer v)

def TamePotentialReference : Prop :=
  ∀ (v : FinitePrime K), 5 ≤ residueCharacteristic v →
    ∃ x y : LocalField v, (localShort x y).Δ ≠ 0 ∧
      1 < localValuation v ((localShort x y).c₄^3/(localShort x y).Δ) ∧
      localValuation v (-(localShort x y).c₆/(localShort x y).c₄) = 1 ∧
      (∃ t : LocalField v, t^2 = -(localShort x y).c₆/(localShort x y).c₄) ∧
      R.bit v (localShortTwist x y (finiteUnitsMap v (globalUniformizer v))) +
        R.bit v (localShort x y) = 1+normBit (finiteUnitsMap v (globalUniformizer v)) (-1)

theorem kramer_reference_change (hS : PotentialSignInput R) (hI : IntegralJSignStability R)
    (hv : 5 ≤ residueCharacteristic v) (x y : F) (hd : (localShort x y).Δ ≠ 0)
    (hg : 1 < w ((localShort x y).c₄^3/(localShort x y).Δ))
    (V : WeierstrassCurve F) (hV : V.Δ ≠ 0) (hv' : 1 < w (V.c₄^3/V.Δ))
    (e : Fˣ) (he : w e.val = 1) (ha : -V.c₆ / V.c₄ = e.val * (-(localShort x y).c₆ / (localShort x y).c₄)) :
    R.bit v V + R.bit v (localShort x y) =
      (localConductorExponent v hC (localShort x y) : ZMod 2) *
        (if ∃ t : F, t^2=e.val then 0 else 1) := by
  obtain ⟨a,t,ho,h⟩ := kramer_global_unit v e he
  obtain ⟨h₁,h₂,h₃⟩ := kramer_potential_twist v x y (finiteUnitsMap v a) hd hg
  have hr := hS v _ _ h₁ hV h₂ hv' ⟨t.val,t.ne_zero,by
    rw [ha,h₃,h,Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc]⟩
  have ht := kramer_root_unramified v R (local_sign_direct R hS hI) a
    (kramer_tame_six v hv) (ho ▸ dvd_zero (2:ℤ)) x y hd
  rw [hr] at ht
  rw [ht]
  congr 1
  by_cases hz : ∃ t : F, t^2=e.val
  · rw [ite_eq_left hz]
    obtain ⟨z,hz'⟩ := hz
    have h₄ : (z/t.val)^2 = (finiteUnitsMap v a).val := by
      rw [div_pow,hz',h,Units.val_mul,Units.val_pow_eq_pow_val,mul_div_cancel_left₀ _
        (pow_ne_zero _ t.ne_zero)]
    rw [finiteHilbertBit]
    have hn : z/t.val ≠ 0 := fun ho' => (finiteUnitsMap v a).ne_zero (by rw [←h₄,ho',zero_pow (by decide)])
    apply (normBit_eq_zero _ _).mpr
    refine ⟨((π).val+1)/2,((π).val-1)/(2*(z/t.val)),?_⟩
    rw [←h₄,show ((π).val-1)/(2*(z/t.val)) = (((π).val-1)/2)/(z/t.val) by rw [div_div_eq_mul_div]; field_simp]
    rw [div_pow (_/2) (z/t.val),mul_div_cancel₀ _ (pow_ne_zero _ hn)]
    ring
  rw [ite_eq_right hz,finiteHilbertBit]
  exact kramer_unramified_uniformizer v (kramer_tame_six v hv) a (ho ▸ dvd_zero (2:ℤ))
    (fun z hz' => hz ⟨t.val*z,by rw [mul_pow,hz',h,Units.val_mul,Units.val_pow_eq_pow_val]⟩)

end SelmerRank.HigherRecord

