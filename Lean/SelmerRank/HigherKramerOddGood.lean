import SelmerRank.HigherKramerQuotient
import SelmerRank.HigherKramerGlobal
import SelmerRank.HigherKramerGood
import SelmerRank.HigherKramerRamifiedSign

/-! Reduction of the ramified good case to a sign on integral
unit-discriminant models and global quadratic parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerOddGoodChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_card (x y : F) (d u t : Fˣ) (a : Kˣ)
    (h : ∀ z : F, z^2 ≠ d.val) (hd : (localShort x y).Δ ≠ 0)
    (he : d = t^2 * finiteUnitsMap v a) (ha : ¬ (2:ℤ) ∣ ordPrime K v a)
    (p : A × A) (hp : (⟨u,0,0,0⟩ : VariableChange F) • localShort x y = localEquation v p)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hg : w (localEquation v p).Δ = 1) :
    Nat.card (ellipticNormQuotient v a ha p) = 2 ^ quadraticNormDimension d h (localShort x y) := by
  let W := localShort x y
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  let C : VariableChange F := ⟨u,0,0,0⟩
  have hc : Nat.card (ellipticNormQuotient v a ha p) = Nat.card (quadraticNormQuotient d h W) := by
    rw [←kramer_norm_card_change d h W C,kramer_norm_card_scale d _ t h
      (odd_order_local_nonsquare v a ha) he]
    change _ = Nat.card (quadraticNormQuotient _ _ ((⟨u,0,0,0⟩ : VariableChange F) • localShort x y))
    rw [hp]
    rfl
  let : Finite (quadraticNormQuotient d h W) := by
    apply Nat.finite_of_card_ne_zero
    rw [←hc,goodRamifiedNorm_card (good_ramified_direct K) v a ha p hv hg]
    let : Finite (residueShortCurve v p).toAffine.Point := finitePoints_of_finite _
    let : Nonempty {P : (residueShortCurve v p).toAffine.Point // P+P = 0} := ⟨⟨0,zero_add _⟩⟩
    exact Nat.card_pos.ne'
  exact hc.trans (prime_module_card 2 (quadraticNormQuotient_two_kills d h W))

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

theorem kramer_odd_good (hs : RamifiedGoodSign R) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (x y : F) (d u : Fˣ) (h : ∀ z : F, z^2 ≠ d.val) (hd : (localShort x y).Δ ≠ 0)
    (he : ¬ (2:ℤ) ∣ (w d.val).log) (p : A × A)
    (hp : (⟨u,0,0,0⟩ : VariableChange F) • localShort x y = localEquation v p)
    (hg : w (localEquation v p).Δ = 1) :
    (quadraticNormDimension d h (localShort x y) : ZMod 2) =
      R.bit v (localShortTwist x y d) + R.bit v (localShort x y) +
        normBit d (-1 * Units.mk0 _ hd) := by
  obtain ⟨a,t,ha,ht⟩ := kramer_global_parameter v d he
  have h₁ := kramer_ramified_sign R hs v a ha p _ hv hg (kramer_odd_card v x y d u t a h hd ht ha p hp hv hg)
  have h₂ := R.change v _ (⟨u,0,0,0⟩ : VariableChange F) hd
  rw [hp] at h₂
  have hT : (localShortTwist x y d).Δ ≠ 0 := by
    have ht' : (localShortTwist x y d).Δ = d.val^6 * (localShort x y).Δ := by
      simp [localShortTwist,localShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
        WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
      ring
    rw [ht']
    exact mul_ne_zero (pow_ne_zero _ d.ne_zero) hd
  have h₃ := R.change v _ (⟨u*t,0,0,0⟩ : VariableChange F) hT
  rw [kramer_twist_normalize v x y d u t _ ht p hp] at h₃
  have hn : (localEquation v p).Δ ≠ 0 := by
    rw [←hp,variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
  have h₄ : localDiscUnit v p = u⁻¹^12 * Units.mk0 _ hd := by
    rw [localDiscUnit,dite_eq_left hn]
    apply Units.ext
    rw [Units.val_mk0,←hp,variableChange_Δ]
    rfl
  have h₅ := congrArg (fun z => normBit z (-1 * Units.mk0 _ hd)) ht
  rw [mul_comm _ (finiteUnitsMap v a),normBit_square_mul] at h₅
  rw [←h₂,←h₃,h₅,←h₁,h₄,
    mul_left_comm (-1),normBit_mul _ (local_norm_index_dvd v _),normBit_pow_even _ _ 6,zero_add]
  rfl

def KramerBadInput {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) : Prop :=
  ∀ (v : FinitePrime K) (x y : LocalField v) (d : (LocalField v)ˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ d.val) (hd : (localShort x y).Δ ≠ 0),
      (residueCharacteristic v < 5 ∨ localConductorExponent v hC (localShort x y) ≠ 0) →
      (quadraticNormDimension d h (localShort x y) : ZMod 2) =
        R.bit v (localShortTwist x y d) + R.bit v (localShort x y) +
          normBit d (-1 * Units.mk0 _ hd)

theorem kramer_good_direct {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hs : RamifiedGoodSign R) (H : KramerBadInput R) : KramerTunnellFiniteInput R := by
  intro v x y d
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd
  by_cases hg : residueCharacteristic v < 5 ∨ localConductorExponent v hC (localShort x y) ≠ 0
  · exact H v x y d h hd hg
  push Not at hg
  obtain ⟨u,p,hp,hq⟩ := kramer_good_model v hC hg.1 x y hd hg.2
  by_cases he : (2:ℤ) ∣ (localValuation v d.val).log
  · exact kramer_even_good v R (kramer_tame_six v hg.1) x y d u h hd he p hp hq
  · exact kramer_odd_good v R hs (kramer_tame_six v hg.1) x y d u h hd he p hp hq

end SelmerRank.HigherRecord

