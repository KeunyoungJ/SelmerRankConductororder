import SelmerRank.HigherKramerGlobalUnit
import SelmerRank.HigherKramerOddRootTwist
import SelmerRank.HigherPotentialConductor
import SelmerRank.HigherPotentialSign

/-! Local twists of a potentially multiplicative short equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerPotentialSignChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

theorem kramer_potential_twist (x y : F) (a : Fˣ)
    (hd : (localShort x y).Δ ≠ 0) (hg : 1 < w ((localShort x y).c₄^3/(localShort x y).Δ)) :
    (localShortTwist x y a).Δ ≠ 0 ∧
      1 < w ((localShortTwist x y a).c₄^3/(localShortTwist x y a).Δ) ∧
      -(localShortTwist x y a).c₆/(localShortTwist x y a).c₄ =
        a.val * (-(localShort x y).c₆/(localShort x y).c₄) := by
  have ha : (localShortTwist x y a).Δ = a.val^6 * (localShort x y).Δ := by
    simp [localShortTwist,localShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hb : (localShortTwist x y a).c₄ = a.val^2 * (localShort x y).c₄ := by
    simp [localShortTwist,localShort,WeierstrassCurve.c₄,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have hc : (localShortTwist x y a).c₆ = a.val^3 * (localShort x y).c₆ := by
    simp [localShortTwist,localShort,WeierstrassCurve.c₆,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆]
    ring
  refine ⟨ha ▸ mul_ne_zero (pow_ne_zero _ a.ne_zero) hd,?_,?_⟩
  · rw [hb,ha,mul_pow,←pow_mul,mul_div_mul_left _ _ (pow_ne_zero _ a.ne_zero)]
    exact hg
  · rw [hc,hb,neg_mul_eq_mul_neg,pow_succ,mul_assoc,mul_div_mul_left _ _
      (pow_ne_zero 2 a.ne_zero),mul_div_assoc]

theorem kramer_potential_conductor (hC : LocalConductorInput K)
    (hv : 5 ≤ residueCharacteristic v) (W : WeierstrassCurve F)
    (hd : W.Δ ≠ 0) (hg : 1 < w (W.c₄^3/W.Δ))
    (n : ℤ) (hn : w (-W.c₆/W.c₄) = WithZero.exp (-n)) :
    (localConductorExponent v hC W : ZMod 2) = 1+n := by
  obtain ⟨r,m,_,he,hf⟩ := local_potential_exponent v W hC hv hd hg
  rw [map_mul,map_pow,hn,←WithZero.exp_log ((w).ne_zero_iff.mpr r.ne_zero),
    ←WithZero.exp_nsmul,←WithZero.exp_add,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at he
  rw [←Int.cast_natCast,hf,Int.cast_add,Int.cast_one]
  congr 1
  rw [ZMod.intCast_eq_intCast_iff']
  change m % 2 = n % 2
  omega

end SelmerRank.HigherRecord

