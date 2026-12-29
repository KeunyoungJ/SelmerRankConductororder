import SelmerRank.HigherHilbertLocalPair
import SelmerRank.LocalSquareNeighborhood

/-! Every local parameter of odd order has a global representative
of odd order in the same local square class. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v

theorem kramer_global_parameter (d : Fˣ) (h : ¬ (2:ℤ) ∣ (w d.val).log) :
    ∃ (a : Kˣ) (t : Fˣ), ¬ (2:ℤ) ∣ ordPrime K v a ∧ d = t^2 * finiteUnitsMap v a := by
  let n := 2*localNatOrder v 2+1
  let f := fun z : F => z / d.val
  have ho : IsOpen (f ⁻¹' {x | w (x-1) ≤ residueThreshold n}) :=
    (localValuation_ball_open v n 1).preimage (continuous_id.div_const d.val)
  obtain ⟨z,hz⟩ := (v.denseRange_algebraMap K).exists_mem_open ho
    ⟨d.val,by change w (d.val/d.val-1) ≤ _; rw [div_self d.ne_zero,sub_self,map_zero]; exact zero_le⟩
  change w (algebraMap K F z/d.val-1) ≤ residueThreshold n at hz
  obtain ⟨r,hr⟩ := square_of_close_one v _ hz
  have hr₀ : r ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at hr
    rw [←hr,zero_sub,(w).map_neg,map_one] at hz
    rw [show n = 2*localNatOrder v 2+1 from rfl,residueThreshold,←WithZero.exp_zero,
      WithZero.exp_le_exp] at hz
    omega
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he,map_zero,zero_div] at hr
    exact pow_ne_zero _ hr₀ hr
  let a := Units.mk0 z hz₀
  let t := (Units.mk0 r hr₀)⁻¹
  have he : d = t^2 * finiteUnitsMap v a := by
    apply Units.ext
    change d.val = r⁻¹^2 * algebraMap K F z
    rw [inv_pow,hr]
    field_simp [((map_ne_zero (algebraMap K F)).mpr hz₀)]
  refine ⟨a,t,?_,he⟩
  rw [he,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,
    WithZero.log_mul (pow_ne_zero _ ((map_ne_zero w).mpr t.ne_zero)) ((map_ne_zero w).mpr (finiteUnitsMap v a).ne_zero),
    WithZero.log_pow] at h
  change ¬ (2:ℤ) ∣ _ + (w (algebraMap K F a.val)).log at h
  rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,WithZero.log_exp] at h
  norm_num at h
  omega

end SelmerRank.HigherRecord

