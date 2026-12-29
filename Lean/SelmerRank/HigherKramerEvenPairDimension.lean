import SelmerRank.HigherKramerOddRoots
import SelmerRank.HigherKramerThreeDominance
import SelmerRank.HigherKramerOddDerivativeDirect
import SelmerRank.HigherKramerOddCenterDimension
import SelmerRank.HigherKramerOddPairNormDirect

/-! At three the remaining odd-place norm problem has an even pair discriminant order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def WildEvenPairDimension (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p → ordPrime K v a = 0 →
      residueCharacteristic v = 3 → (2:LocalResidue v) ≠ 0 →
      localValuation v (localEquation v p).Δ ≠ 1 →
      (localConductorExponent v hC (localEquation v p) = 1 ∨
        localConductorExponent v hC (localEquation v p) = 2) →
      ∀ r : LocalField v, r^3+(p.1:LocalField v)*r+(p.2:LocalField v) = 0 →
      (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:LocalField v)) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
        (completionOrder v (localEquation v p).Δ : ZMod 2)

theorem kramer_odd_pair_direct (hC : LocalConductorInput K)
    (H : WildEvenPairDimension hC) : WildOddRootDimension hC := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp ha hv h₂ hg hf r hr
  by_cases he : (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F))
  · exact H v p a h hd hp ha hv h₂ hg hf r hr he
  obtain ⟨hΔ,hf'⟩ := kramer_three_dominance v hC hv p hd hf r hr he
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  change (quadraticNormDimension (finiteUnitsMap v a) h W : ZMod 2) =
    (localConductorExponent v hC (localEquation v p) : ZMod 2) +
      (completionOrder v (localEquation v p).Δ : ZMod 2)
  rw [hΔ]
  rcases hf' with ⟨hc,hc'⟩|⟨hD,hf''⟩
  · rw [kramer_odd_derivative_direct v h₂ a ha h W hd r hr he hc,hc']
    decide
  rw [hf'',add_right_comm,bit_add_self,zero_add]
  by_cases hm : (2:ℤ) ∣ completionOrder v (3*r)
  · rw [kramer_odd_pair_norm_direct v h₂ a ha h W r hr hm hD he,
      show (completionOrder v (3*r) : ZMod 2) = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm]
    rfl
  rw [kramer_odd_center_dimension v h₂ a ha h W r hr hm he]
  exact (show ∀ x : ZMod 2, x ≠ 0 → 1 = x by decide) _
    (fun e => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))

end SelmerRank.HigherRecord

