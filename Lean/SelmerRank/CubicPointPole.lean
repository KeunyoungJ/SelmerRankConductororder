import SelmerRank.CubicPointNormal
import SelmerRank.QuarticLocalRepresentative

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
namespace TernaryCubic

def poleModel (B p r t : F) : TernaryCubic F :=
  ofCoordinates ![0,0,-1,t⁻¹,0,t*(t^2-p),-1,t^2-p,-(t^2*(t^2-p)),B*(t^2*r)]

/-- Replace the slope coordinate by a slope tangent to the pole.
The determinant factor is t² and no integral inverse of 2 or 3 is used. -/
theorem slope_pole_transform [Infinite F] (A B p q r t : F) (ht : t ≠ 0)
    (hq : q=p*t) (hA : A=p*(t^2-p)-B*r) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      (slopeModel A p q).transform g = poleModel B p r t := by
  let g := !![t⁻¹,-1,0;0,t⁻¹,-t;0,0,1]
  have hg : g.det = t⁻¹^2 := by simp [g,Matrix.det_fin_three,pow_two]
  refine ⟨g,hg.trans_ne (pow_ne_zero _ (inv_ne_zero ht)),?_⟩
  apply eq_of_evalAt
  intro x y z
  rw [evalAt_transform,hg,slopeModel_eval,poleModel,evalAt_ofCoordinates,hq,hA]
  simp [g]
  field_simp
  ring

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem slope_pole_values (A B p q : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (hp : 1 < localValuation v p)
    (he : q^2=p^3+A*p+B) :
    let t := q/p
    let r := p⁻¹
    t ≠ 0 ∧ localValuation v t⁻¹ ≤ 1 ∧ localValuation v (t^2*r) = 1 ∧ localValuation v r ≤ 1 := by
  obtain ⟨l,hl,hp',hq'⟩ := quartic_nonintegral_point_orders v A B p q hA hB hp he
  let w := localValuation v
  let t := q/p
  let r := p⁻¹
  have ht : w t = WithZero.exp (l:ℤ) := by
    unfold t w
    rw [map_div₀,hq',hp',← WithZero.exp_sub]
    congr 1
    ring
  have hr : w r = WithZero.exp (- (2*(l:ℤ))) := by
    unfold r w
    rw [map_inv₀,hp',WithZero.exp_neg]
  change t ≠ 0 ∧ w t⁻¹ ≤ 1 ∧ w (t^2*r) = 1 ∧ w r ≤ 1
  refine ⟨?_,?_,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at ht
    exact WithZero.exp_ne_zero ht.symm
  · rw [map_inv₀,ht,←WithZero.exp_neg,← WithZero.exp_zero,WithZero.exp_le_exp]
    omega
  · rw [map_mul,map_pow,ht,hr,← WithZero.exp_nsmul,nsmul_eq_mul,← WithZero.exp_add,
      Nat.cast_ofNat,add_neg_cancel,WithZero.exp_zero]
  · rw [hr,← WithZero.exp_zero,WithZero.exp_le_exp]
    omega

end TernaryCubic

end SelmerRank
