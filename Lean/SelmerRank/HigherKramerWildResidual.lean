import SelmerRank.HigherKramerRamifiedResidual
import SelmerRank.HigherKramerOddUnramified
import SelmerRank.HigherKramerOddDisc

/-! Remove the odd good-reduction cases from the wild
point-norm input. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def KramerWildResidual : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      (ordPrime K v a = 0 ∨ ordPrime K v a = 1) → residueCharacteristic v < 5 →
      ((2:LocalResidue v) = 0 ∨ localValuation v (localEquation v p).Δ ≠ 1) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def WildOddGoodSign : Prop :=
  ∀ (v : FinitePrime K) (d : Kˣ), ordPrime K v d = 1 → residueCharacteristic v < 5 →
    ∀ (p : LocalIntegers v × LocalIntegers v), (2:LocalResidue v) ≠ 0 →
      localValuation v (localEquation v p).Δ = 1 →
      R.bit v (localTwistEquation v d p) = normBit (finiteUnitsMap v d) (-1)

theorem kramer_wild_residual (hW : KramerWildResidual R) (hG : WildOddGoodSign R) :
    KramerWildPrimitive R := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv
  by_cases h₁ : (2:LocalResidue v) = 0 ∨ localValuation v (localEquation v p).Δ ≠ 1
  · exact hW v p a h hd hp he hv h₁
  push Not at h₁
  rcases he with he|he
  · have hu : localValuation v (finiteUnitsMap v a).val = 1 := by
      change localValuation v (algebraMap K F a.val) = 1
      rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
    let b : LocalIntegers v := ⟨_,hu.le⟩
    have hb : ¬IsSquare (IsLocalRing.residue _ b) := by
      intro hs
      obtain ⟨z,hz⟩ := kramer_odd_residue_lift v h₁.1 b
        ((localResidue_nonzero_iff_valuation_one v b).mpr hu) hs
      exact h z hz
    rw [localDiscUnit,dite_eq_left hd]
    exact kramer_odd_good_unramified v R h₁.1 _ h b rfl hb p h₁.2 hd
  · have ho : ¬ (2:ℤ) ∣ ordPrime K v a := by rw [he]; decide
    have hh := kramer_odd_good_dimension v a ho p h₁.1 h₁.2
    rw [show h = odd_order_local_nonsquare v a ho from Subsingleton.elim _ _,hh,
      hG v a he hv p h₁.1 h₁.2,kramer_unit_root v R _ (localEquation_integral v p) h₁.2,
      add_zero,normBit_mul _ (local_norm_index_dvd v _),←add_assoc,bit_add_self,zero_add]

end SelmerRank.HigherRecord

