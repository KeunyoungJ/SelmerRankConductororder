import SelmerRank.HigherKramerRootHalf
import SelmerRank.LocalOrdersDensity
import SelmerRank.LocalSwan

/-! The isolated root of an additive cubic cannot be halved
when the derivative has order two and the other pair has even
discriminant order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerHalfOrderChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_half_parity (hv : (6:𝓞 K) ∉ v.asIdeal) (r u m : F)
    (hu : u ≠ 0) (hr : w r < 1) (ho : completionOrder v u = 1)
    (hm : m^2 = 3*r+2*u) (hd : (3*r+2*u)*(3*r-2*u) ≠ 0) :
    ¬ (2:ℤ) ∣ completionOrder v ((3*r+2*u)*(3*r-2*u)) := by
  have h₂ := (localTame_constants v hv).1
  have h₄ := (localTame_constants v hv).2.1
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have hu' : w u = WithZero.exp (-1) := by
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hu)]
    exact congrArg WithZero.exp (by unfold completionOrder at ho; omega)
  have hz := (mul_ne_zero_iff.mp hd)
  have hn : m ≠ 0 := fun e => hz.1 (by rw [←hm,e]; simp)
  have h₁ : w (3*r+2*u) < 1 := by
    apply ((w).map_add _ _).trans_lt
    rw [map_mul,map_mul,h₂,h₃,one_mul,one_mul,hu']
    exact max_lt hr (by rw [←WithZero.exp_zero,WithZero.exp_lt_exp]; norm_num)
  have h₅ : w (3*r+2*u) < WithZero.exp (-1) := by
    rw [←hm,map_pow,←WithZero.exp_log ((w).ne_zero_iff.mpr hn),
      ←WithZero.exp_nsmul,WithZero.exp_lt_exp,nsmul_eq_mul]
    rw [←hm,map_pow,←WithZero.exp_log ((w).ne_zero_iff.mpr hn),
      ←WithZero.exp_nsmul,←WithZero.exp_zero,WithZero.exp_lt_exp,nsmul_eq_mul] at h₁
    omega
  have h₆ : w (3*r-2*u) = WithZero.exp (-1) := by
    rw [show 3*r-2*u = 3*r+2*u+(-(4*u)) by ring,(w).map_add_eq_of_lt_right (by
      rw [(w).map_neg,map_mul,h₄,one_mul,hu']
      exact h₅),(w).map_neg,map_mul,h₄,one_mul,hu']
  rw [completionOrder,map_mul,WithZero.log_mul ((w).ne_zero_iff.mpr hz.1) ((w).ne_zero_iff.mpr hz.2),
    h₆,WithZero.log_exp,←hm,map_pow,WithZero.log_pow,nsmul_eq_mul]
  omega

theorem kramer_half_obstruction (hv : (6:𝓞 K) ∉ v.asIdeal)
    (W : WeierstrassCurve F) [W.IsShortNF] (r : F) (hr : shortRhs W r = 0)
    (hr' : W.toAffine.Nonsingular r 0) (hu : w r < 1)
    (h₁ : completionOrder v (3*r^2+W.a₄) = 2)
    (h₂ : (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄)) (hd : -3*r^2-4*W.a₄ ≠ 0) :
    ∀ P : W.toAffine.Point, 2 • P ≠ .some r 0 hr' := by
  intro P he
  obtain ⟨u,m,hu',hc,hm⟩ := kramer_half_root W r hr hr' P he
  have ho : completionOrder v u = 1 := by
    rw [←hc,completionOrder,map_pow,WithZero.log_pow,nsmul_eq_mul] at h₁
    unfold completionOrder
    omega
  have h₃ : (3*r+2*u)*(3*r-2*u) = -3*r^2-4*W.a₄ := by linear_combination -4*hc
  exact kramer_half_parity v hv r u m hu' hu ho hm (h₃.symm ▸ hd) (h₃.symm ▸ h₂)

end SelmerRank.HigherRecord

