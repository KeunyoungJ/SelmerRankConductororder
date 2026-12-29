import SelmerRank.HigherKramerRamifiedBit
import SelmerRank.HigherKramerOddUnits
import SelmerRank.HigherKramerOddTwistCard
import SelmerRank.HigherKramerOddGoodCard

/-! At odd residue characteristic the discriminant norm bit
computes the point norm dimension for ramified twists of good short equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "F" => LocalField v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v

theorem kramer_odd_disc_parity (d : Kˣ) (h : ¬ (2:ℤ) ∣ ordPrime K v d) (p : A × A)
    (h₂ : (2:k) ≠ 0) (hg : w (localEquation v p).Δ = 1) :
    (Nat.log 2 (Nat.card {P : (residueShortCurve v p).toAffine.Point // P+P = 0}) : ZMod 2) =
      normBit (finiteUnitsMap v d) (localDiscUnit v p) := by
  let : Fintype k := Fintype.ofFinite _
  let D := localDiscriminant v p
  have hD : w (D:F) = 1 := (localEquation_disc v p) ▸ hg
  have hd : (localEquation v p).Δ ≠ 0 := by
    intro he
    rw [he,map_zero] at hg
    exact zero_ne_one hg
  have he : (localDiscUnit v p).val = (D:F) := by
    rw [localDiscUnit,dite_eq_left hd,Units.val_mk0,localEquation_disc]
  have ha : w (localDiscUnit v p).val = 1 := he ▸ hD
  have hD' : (residueShortCurve v p).Δ = φ D := by
    simp [residueShortCurve,D,localDiscriminant,localForm,map_ofNat,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hn : (residueShortCurve v p).Δ ≠ 0 := hD'.symm ▸
    (localResidue_nonzero_iff_valuation_one v _).mpr hD
  have hres : φ ⟨(localDiscUnit v p).val,ha.le⟩ = (residueShortCurve v p).Δ :=
    (congrArg φ (Subtype.ext he)).trans hD'.symm
  rw [show residueShortCurve v p = ⟨0,0,0,φ p.1,φ p.2⟩ from rfl,
    kramer_residue_parity _ _ h₂ hn,normBit]
  have hmem : localDiscUnit v p ∈ quadraticNorms (finiteUnitsMap v d) ↔
      IsSquare (residueShortCurve v p).Δ := by
    rw [←hres]
    exact ⟨hilbert_odd_unit v d h _ ha,fun hs => kramer_odd_unit_square v h₂ _ ha hs _⟩
  simp only [hmem,residueShortCurve]

local instance kramerOddDiscChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_good_dimension (d : Kˣ) (h : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : A × A) (h₂ : (2:k) ≠ 0) (hg : w (localEquation v p).Δ = 1) :
    (quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d h)
      (localEquation v p) : ZMod 2) = normBit (finiteUnitsMap v d) (localDiscUnit v p) := by
  let W := localEquation v p
  let a := finiteUnitsMap v d
  let e := odd_order_local_nonsquare v d h
  have hd : W.Δ ≠ 0 := by intro he; change w W.Δ = 1 at hg; rw [he,map_zero] at hg; exact zero_ne_one hg
  have hcard := kramer_finite_card v a e W hd
  have ht := kramer_odd_good_card v d h p h₂ hg
  change Nat.card (quadraticNormQuotient a e W) = _ at ht
  rw [←kramer_odd_disc_parity v d h p h₂ hg,←ht,hcard,Nat.log_pow (by decide : 1 < 2)]

end SelmerRank.HigherRecord

