import SelmerRank.CorankIsogeny
import SelmerRank.TwistPositiveGroup

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem twist_square_identity (u : Kˣ) (E : IsoClass K) :
    twist (squareClass (u^2)) E = E := by
  rw [map_pow,squareClass_sq,twist_one]

theorem finiteTwistNormIndex_square (E : IsoClass K) (u : Kˣ) (v : FinitePrime K) :
    finiteTwistNormIndex E (u^2) v = 0 := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  unfold finiteTwistNormIndex
  apply localNormIndex_split _ _ (finiteUnitsMap v u : LocalField v)
  rw [map_pow,Units.val_pow_eq_pow_val]

theorem archTwistNormIndex_square (E : IsoClass K) (u : Kˣ) (v : NumberField.InfinitePlace K) :
    archTwistNormIndex E (u^2) v = 0 := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  unfold archTwistNormIndex
  apply localNormIndex_split _ _ (archUnitsMap v u : v.Completion)
  rw [map_pow,Units.val_pow_eq_pow_val]

theorem kramer_square (m : IsoClass K → ℕ) (E : IsoClass K) (u : Kˣ) :
    ((m (twist (squareClass (u^2)) E) + m E : ℕ) : ZMod 2) =
      (∑ᶠ v, (finiteTwistNormIndex E (u^2) v : ZMod 2)) +
      (∑ v : NumberField.InfinitePlace K, (archTwistNormIndex E (u^2) v : ZMod 2)) := by
  rw [twist_square_identity]
  simp only [finiteTwistNormIndex_square,archTwistNormIndex_square,Nat.cast_zero,finsum_zero,Finset.sum_const_zero,add_zero,Nat.cast_add]
  rw [← two_mul]
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

def KramerCorankNonsquare (m : IsoClass K → ℕ) : Prop :=
  ∀ E : IsoClass K, ∀ d : Kˣ, (∀ u : Kˣ, d ≠ u^2) →
    ((m (twist (squareClass d) E) + m E : ℕ) : ZMod 2) =
      (∑ᶠ v, (finiteTwistNormIndex E d v : ZMod 2)) +
      (∑ v : NumberField.InfinitePlace K, (archTwistNormIndex E d v : ZMod 2))

theorem KramerCorankNonsquare.to_all (m : IsoClass K → ℕ) (h : KramerCorankNonsquare m) :
    KramerCorankComparison m := by
  intro E d
  by_cases hd : ∃ u : Kˣ, d=u^2
  · obtain ⟨u,rfl⟩ := hd
    exact kramer_square m E u
  · exact h E d (by simpa only [not_exists] using hd)

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

theorem kramerTunnell_square (E : IsoClass K) (u : Kˣ) :
    (∀ v : FinitePrime K, (finiteTwistNormIndex E (u^2) v : ZMod 2) =
      finiteRootBit R (twist (squareClass (u^2)) E) v + finiteRootBit R E v +
        finiteHilbertBit v (u^2) (negativeDiscUnit E)) ∧
    (∀ v : NumberField.InfinitePlace K, (archTwistNormIndex E (u^2) v : ZMod 2) =
        archHilbertBit v (u^2) (negativeDiscUnit E)) := by
  constructor
  · intro v
    rw [finiteTwistNormIndex_square,twist_square_identity,finiteHilbert_square_left,Nat.cast_zero,add_zero]
    rw [← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro v
    rw [archTwistNormIndex_square,Nat.cast_zero,archHilbertBit,map_pow]
    symm
    exact normBit_split _ _ (by
      rw [← map_ofNat (algebraMap K v.Completion) 2]
      exact (map_ne_zero_iff _ (algebraMap K v.Completion).injective).mpr (by norm_num))

def KramerTunnellNonsquare : Prop :=
  ∀ E : IsoClass K, ∀ d : Kˣ, (∀ u : Kˣ, d ≠ u^2) →
    (∀ v : FinitePrime K, (finiteTwistNormIndex E d v : ZMod 2) =
      finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v +
        finiteHilbertBit v d (negativeDiscUnit E)) ∧
    (∀ v : NumberField.InfinitePlace K, (archTwistNormIndex E d v : ZMod 2) =
        archHilbertBit v d (negativeDiscUnit E))

theorem KramerTunnellNonsquare.to_all (h : KramerTunnellNonsquare R) : KramerTunnellParityInput R := by
  intro E d
  by_cases hd : ∃ u : Kˣ, d=u^2
  · obtain ⟨u,rfl⟩ := hd
    exact kramerTunnell_square R E u
  · exact h E d (by simpa only [not_exists] using hd)

end SelmerRank
