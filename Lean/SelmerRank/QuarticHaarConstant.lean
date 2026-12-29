import SelmerRank.QuarticHaarEulerProduct
import SelmerRank.DiscriminantHeight

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable (K : Type) [Field K] [NumberField K]

theorem quarticLocalJacobian_norm_finiteSupport :
  (fun v : FinitePrime K=>‖(1536:LocalField v)‖).HasFiniteMulSupport := by
  apply eventually_cofinite.mp
  filter_upwards [localNatOrder_natCast_cofinite (K:=K) 1536 (by decide)] with v hv
  have he : ‖(1536:LocalField v)‖=(primeNorm v)^(-(localNatOrder v (1536:LocalIntegers v):ℤ)) :=
    localField_norm_integral v 1536 (localNatCast_ne_zero v (by decide : (1536:ℕ)≠0))
  change localNatOrder v (1536:LocalIntegers v)=0 at hv
  rw [he,hv]
  norm_num

theorem quarticJacobian_global_norm :
    (1536:ℝ)^(Module.finrank ℚ K) *
      (∏' v : FinitePrime K,‖(1536:LocalField v)‖)=1 := by
  have hp := NumberField.prod_abs_eq_one (show (1536:K)≠0 by norm_num)
  rw [←finprod_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K:=K)).symm] at hp
  change (∏ v : InfinitePlace K,v (1536:K)^v.mult) *
    (∏ᶠ v : FinitePrime K,NumberField.FinitePlace.mk v (1536:K))=1 at hp
  have harch (v : InfinitePlace K) : v (1536:K)=1536 := v.map_natCast (1536:ℕ)
  have hfin (v : FinitePrime K) : ‖(1536:LocalField v)‖=NumberField.FinitePlace.mk v (1536:K) := by
    simp only [NumberField.FinitePlace.mk_apply,map_ofNat]
  simp_rw [harch,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,←hfin] at hp
  rw [tprod_eq_finprod (quarticLocalJacobian_norm_finiteSupport K)]
  exact hp

theorem quarticHaarFactor_global :
    (1536:ℝ)^(Module.finrank ℚ K) *
      (∏' v : FinitePrime K,quarticLocalPushforwardFactor v)=
        ∏' v : FinitePrime K,(1-(primeNorm v)⁻¹^2) := by
  let f (v : FinitePrime K) := ‖(1536:LocalField v)‖
  let g (v : FinitePrime K) := 1-(primeNorm v)⁻¹^2
  have hf : Multipliable f :=
    multipliable_of_hasFiniteMulSupport (quarticLocalJacobian_norm_finiteSupport K)
  have hgS : Summable (fun v=>g v-1) := by
    apply (quarticLocalPushforwardFactor_defect (K:=K)).congr_cofinite
    filter_upwards [quarticLocalPushforwardFactor_good (K:=K)] with v hv
    simp [g,hv]
  have hlog : Summable (fun v=>Real.log (g v)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hgS
  have hgpos (v : FinitePrime K) : 0<g v := by
    have hq := primeNorm_gt_one v
    have hi := (inv_lt_one₀ (zero_lt_one.trans hq)).mpr hq
    exact sub_pos.mpr (pow_lt_one₀ (inv_nonneg.mpr (zero_lt_one.trans hq).le) hi (by decide))
  have hg : Multipliable g := Real.multipliable_of_summable_log hgpos hlog
  change (1536:ℝ)^(Module.finrank ℚ K)*(∏' v,f v*g v)=∏' v,g v
  rw [hf.tprod_mul hg,←mul_assoc,quarticJacobian_global_norm K,one_mul]

end SelmerRank
