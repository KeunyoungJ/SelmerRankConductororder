import SelmerRank.QuarticLocalHaarPatch
import SelmerRank.PrimeSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticLocalPushforwardFactor_pos (v : FinitePrime K) :
    0<quarticLocalPushforwardFactor v := by
  have hq := primeNorm_gt_one v
  have hi : (primeNorm v)⁻¹<1 := inv_lt_one₀ (zero_lt_one.trans hq) |>.mpr hq
  have h : (primeNorm v)⁻¹^2<1 := pow_lt_one₀ (by positivity) hi (by decide)
  exact mul_pos (norm_pos_iff.mpr (by norm_num)) (sub_pos.mpr h)

theorem quarticLocalPushforwardFactor_good :
    ∀ᶠ v : FinitePrime K in cofinite,
      quarticLocalPushforwardFactor v=1-(primeNorm v)⁻¹^2 := by
  filter_upwards [localNatOrder_natCast_cofinite (K:=K) 1536 (by decide)] with v hv
  unfold quarticLocalPushforwardFactor
  have he : ‖(1536:LocalField v)‖=(primeNorm v)^(-(localNatOrder v (1536:LocalIntegers v):ℤ)) :=
    localField_norm_integral v 1536 (localNatCast_ne_zero v (by decide : (1536:ℕ)≠0))
  change localNatOrder v (1536:LocalIntegers v)=0 at hv
  rw [he,hv,Int.natCast_zero,neg_zero,zpow_zero,one_mul]

theorem quarticLocalPushforwardFactor_defect :
    Summable (fun v : FinitePrime K=>quarticLocalPushforwardFactor v-1) := by
  have h : Summable (fun v : FinitePrime K=>-((primeNorm v)⁻¹^2)) := by
    apply (primeNorm_series (K:=K) (s:=2) (by norm_num)).neg.congr
    intro v
    rw [Real.rpow_ofNat,one_div,inv_pow]
  apply h.congr_cofinite
  filter_upwards [quarticLocalPushforwardFactor_good (K:=K)] with v hv
  rw [hv]
  ring

/-- The product of the actual finite-place Haar factors converges to a
strictly positive real number independently of the content. -/
theorem quarticLocalPushforwardFactor_product :
    HasProd (quarticLocalPushforwardFactor : FinitePrime K→ℝ)
      (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) ∧
      0<∏' v : FinitePrime K,quarticLocalPushforwardFactor v := by
  have hpos := quarticLocalPushforwardFactor_pos (K:=K)
  have h := Real.summable_log_one_add_of_summable (quarticLocalPushforwardFactor_defect (K:=K))
  have hlog : Summable (fun v : FinitePrime K=>Real.log (quarticLocalPushforwardFactor v)) := by
    simpa only [add_sub_cancel] using h
  exact ⟨(Real.multipliable_of_summable_log hpos hlog).hasProd,
    (Real.rexp_tsum_eq_tprod hpos hlog) ▸ Real.exp_pos _⟩

end SelmerRank
