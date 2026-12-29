import SelmerRank.HigherPotentialSquare
import SelmerRank.HigherRootBit

/-! For potentially multiplicative reduction it suffices to know
the dependence of the sign on the splitting square class. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def PotentialSignInput : Prop :=
  ∀ (v : FinitePrime K) (W V : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 → V.Δ ≠ 0 →
    1 < localValuation v (W.c₄^3/W.Δ) → 1 < localValuation v (V.c₄^3/V.Δ) →
    (∃ u : LocalField v, u ≠ 0 ∧ -V.c₆/V.c₄ = u^2 * (-W.c₆/W.c₄)) →
    R.bit v W = R.bit v V

def IntegralJSignStability : Prop :=
  ∀ (v : FinitePrime K) (a : LocalIntegers v × LocalIntegers v), localForm v a ≠ 0 →
    localConductorExponent v hC (localEquation v a) ≠ 0 →
    localValuation v ((localEquation v a).c₄^3/(localEquation v a).Δ) ≤ 1 →
    ∃ n : ℕ, ∀ b, localPairCongruent v n a b → localForm v b ≠ 0 →
      R.bit v (localEquation v a) = R.bit v (localEquation v b)

theorem local_sign_direct (hP : PotentialSignInput R) (hI : IntegralJSignStability R) :
    LocalBadSignStability R := by
  intro v a ha hc
  by_cases h : 1 < localValuation v ((localEquation v a).c₄^3/(localEquation v a).Δ)
  · have hd := localEquation_nonsingular v a ha
    obtain ⟨n,hn⟩ := local_potential_near v a hd h
    exact ⟨n,fun b hb hb' => hP v _ _ hd (localEquation_nonsingular v b hb') h
      (hn b hb).1 (hn b hb).2⟩
  · exact hI v a ha hc (not_lt.mp h)

end SelmerRank.HigherRecord

