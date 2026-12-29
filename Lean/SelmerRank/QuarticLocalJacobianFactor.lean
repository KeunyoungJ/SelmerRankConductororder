import SelmerRank.QuarticLocalFieldHaar
import SelmerRank.QuarticMattuckMass
import SelmerRank.QuarticLocalChartMeasure

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory NumberField WeierstrassCurve Matrix
open scoped Classical NumberField ENNReal NNReal BigOperators MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localField_norm_integral (a : LocalIntegers v) (ha : a≠0) :
    ‖(a:LocalField v)‖=(primeNorm v)^(-(localNatOrder v a:ℤ)) := by
  rw [NumberField.FinitePlace.norm_def]
  change ((WithZeroMulInt.toNNReal _ (localValuation v a):ℝ≥0):ℝ)=_
  rw [localNatOrder_val v a ha,residueThreshold,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,WithZero.log_exp,NNReal.coe_zpow]
  rfl

theorem quarticLocalJacobian_mass_factor :
    ‖(3072:LocalField v)‖ * primeNorm v ^ localNatOrder v (2:LocalIntegers v)=
      ‖(1536:LocalField v)‖ := by
  have htwo : ‖(2:LocalField v)‖=(primeNorm v)^(-(localNatOrder v (2:LocalIntegers v):ℤ)) := by
    exact localField_norm_integral v 2 (localNatCast_ne_zero v (by decide : (2:ℕ)≠0))
  have hn : ‖(2:LocalField v)‖*primeNorm v ^ localNatOrder v (2:LocalIntegers v)=1 := by
    rw [htwo,_root_.zpow_neg,zpow_natCast,inv_mul_cancel₀]
    exact pow_ne_zero _ (primeNorm_pos v).ne'
  rw [show (3072:LocalField v)=1536*2 by norm_num,norm_mul,mul_assoc,hn,mul_one]

theorem quarticLocalJacobian_mass_volume (W : WeierstrassCurve (LocalField v))
    [W.IsShortNF] [W.IsElliptic] (hM : MattuckInput K) :
    ‖(3072:LocalField v)‖*((localVectorHaar v 3).real (quarticLocalChart0 v)+
      (localVectorHaar v 3).real (quarticLocalChart1 v))*
      (∑ᶠ o : QuarticPoint.SolubleOrbit W,
        (1:ℝ)/Nat.card (MulAction.stabilizer (Matrix.ProjGenLinGroup (Fin 2) (LocalField v))ᵐᵒᵖ o.out.val.val)) =
        ‖(1536:LocalField v)‖*(1-(primeNorm v)⁻¹^2) := by
  rw [quarticLocalChart_volume_sum,(QuarticPoint.solubleOrbit_mass_finitePlace v hM W).2]
  rw [mul_right_comm,quarticLocalJacobian_mass_factor]

end SelmerRank
