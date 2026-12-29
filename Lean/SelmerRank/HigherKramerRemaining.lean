import SelmerRank.HigherKramerUnramifiedNorm

/-! Reduction of the local norm parity input by the good unramified
case at residue characteristic prime to six. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

def GoodUnramifiedCase (v : FinitePrime K) (x y : LocalField v) (d : (LocalField v)ˣ) : Prop :=
  (6:𝓞 K) ∉ v.asIdeal ∧
    ∃ a : LocalIntegers v, (a:LocalField v) = d.val ∧ ¬ IsSquare (IsLocalRing.residue _ a) ∧
      ∃ p : LocalIntegers v × LocalIntegers v, (p.1:LocalField v) = x ∧ (p.2:LocalField v) = y ∧
        localValuation v (localEquation v p).Δ = 1

def RemainingKramerInput : Prop :=
  ∀ (v : FinitePrime K) (x y : LocalField v) (d : (LocalField v)ˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ d.val) (hd : (localShort x y).Δ ≠ 0),
      ¬ GoodUnramifiedCase v x y d →
      (quadraticNormDimension d h (localShort x y) : ZMod 2) =
        R.bit v (localShortTwist x y d) + R.bit v (localShort x y) +
          normBit d (-1 * Units.mk0 _ hd)

theorem kramer_finite_direct (H : RemainingKramerInput R) : KramerTunnellFiniteInput R := by
  intro v x y d
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd
  by_cases hg : GoodUnramifiedCase v x y d
  · obtain ⟨hv,a,ha,hn,p,rfl,rfl,hp⟩ := hg
    exact kramer_good_unramified v R hv d h a ha hn p hp hd
  · exact H v x y d h hd hg

end SelmerRank.HigherRecord

