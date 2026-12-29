import SelmerRank.HigherKramerUniformizer
import SelmerRank.HigherKramerTwistIndex

/-! At an odd tame place an integral model whose ramified twist
has good reduction is covered by the good twist sign formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerRamifiedGoodTwistChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

theorem kramer_good_twist_formula (H : TameRamifiedTwistSign R)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Kˣ) (he : ordPrime K v d = 1)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) (p : A × A)
    (hg : w (localEquation v p).Δ = 1) (hd : (localTwistEquation v d p).Δ ≠ 0) :
    (quadraticNormDimension (finiteUnitsMap v d) h (localTwistEquation v d p) : ZMod 2) =
      R.bit v (localEquation v p) + R.bit v (localTwistEquation v d p) +
        normBit (finiteUnitsMap v d) (-1 * Units.mk0 _ hd) := by
  let a := finiteUnitsMap v d
  let W := localEquation v p
  let V := localTwistEquation v d p
  have hn : ¬ (2:ℤ) ∣ ordPrime K v d := by rw [he]; decide
  have hW : W.Δ ≠ 0 := by
    intro hz
    change w W.Δ = 1 at hg
    rw [hz,map_zero] at hg
    exact zero_ne_one hg
  have hV : V.Δ = a.val^6 * W.Δ := by
    simp [V,W,localTwistEquation,localEquation,finiteUnitsMap,a,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hU : Units.mk0 V.Δ hd = a^6 * localDiscUnit v p := by
    rw [localDiscUnit,dite_eq_left hW]
    exact Units.ext hV
  have h₁ := kramer_twist_index v hv a h p.1 p.2 hW hd
  have h₂ := kramer_ramified_sign R ((kramer_ramified_bit R).mpr H)
    v d hn p (quadraticNormDimension a h W) hv hg (kramer_finite_card v a h W hW)
  change quadraticNormDimension a h W = quadraticNormDimension a h V at h₁
  change (quadraticNormDimension a h V : ZMod 2) = R.bit v W + R.bit v V +
    normBit a (-1*Units.mk0 V.Δ hd)
  rw [←h₁,hU,mul_left_comm (-1),normBit_mul _ (local_norm_index_dvd v _),
    normBit_pow_even _ _ 3,zero_add,add_comm (R.bit v W)]
  exact h₂.symm

end SelmerRank.HigherRecord

