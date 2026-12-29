import SelmerRank.HigherKramerTorsion
import SelmerRank.HigherKramerRamifiedSign
import SelmerRank.HigherHilbertOdd
import SelmerRank.HigherHilbertUnit
import SelmerRank.HigherHilbertLocalPair

/-! In tame good reduction the discriminant norm bit cancels
the elliptic norm dimension for ramified twists. -/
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

theorem kramer_disc_parity (d : Kˣ) (h : ¬ (2:ℤ) ∣ ordPrime K v d) (p : A × A)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hg : w (localEquation v p).Δ = 1) :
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
    kramer_residue_parity _ _ (tameResidue_two_ne_zero v hv) hn,normBit]
  have hmem : localDiscUnit v p ∈ quadraticNorms (finiteUnitsMap v d) ↔
      IsSquare (residueShortCurve v p).Δ := by
    rw [←hres]
    exact ⟨hilbert_odd_unit v d h _ ha,fun hs => hilbert_unit_square v hv _ ha hs _⟩
  simp only [hmem,residueShortCurve]

def TameRamifiedTwistSign {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) : Prop :=
  ∀ (v : FinitePrime K) (d : Kˣ), ¬ (2:ℤ) ∣ ordPrime K v d →
    ∀ (p : LocalIntegers v × LocalIntegers v), (6:𝓞 K) ∉ v.asIdeal →
      localValuation v (localEquation v p).Δ = 1 →
      R.bit v (localTwistEquation v d p) = normBit (finiteUnitsMap v d) (-1)

theorem kramer_ramified_bit {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) :
    RamifiedGoodSign R ↔ TameRamifiedTwistSign R := by
  constructor
  · intro H v d h p hv hg
    have he := H v d h p hv hg
    rw [kramer_disc_parity v d h p hv hg,normBit_mul _ (local_norm_index_dvd v _),←add_assoc,
      add_eq_right] at he
    exact add_eq_zero_iff_eq_neg.mp he |>.trans (by
      exact neg_eq_iff_add_eq_zero.mpr (bit_add_self _))
  · intro H v d h p hv hg
    rw [H v d h p hv hg,kramer_disc_parity v d h p hv hg,normBit_mul _ (local_norm_index_dvd v _),
      ←add_assoc,bit_add_self,zero_add]

end SelmerRank.HigherRecord

