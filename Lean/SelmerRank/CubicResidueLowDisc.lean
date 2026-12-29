import SelmerRank.CubicResidueSplit
import SelmerRank.TwistArithmetic

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

/-- Automatic local solubility from the raw discriminant at any tame place.
The finite-field input concerns only the existence of a smooth projective
zero for a cubic that does not split into lines over the algebraic closure. -/
theorem cubicLocalSoluble_low_disc (hs : FisherSillsCubicSmoothPoint k)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (f : TernaryCubic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discriminant v ≠ 0)
    (hν : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)) ≤ 1) :
    f.HasPoint := by
  have h : ternaryCubicDiscriminant (f.localIntegralCoeffs v hf) ∉ localResidueIdeal v 2 := by
    rw [localResidueIdeal_iff]
    exact not_or.mpr ⟨fun hz=>hd (by rw [←f.localIntegralDiscriminant_map v hf,hz,
      ZeroMemClass.coe_zero]),by omega⟩
  exact cubicSmoothPoint_lift v f hf (cubic_smooth_of_low_disc v hs hv _ h)

theorem cubicLocalSoluble_outside_smallPrimes (hs : FisherSillsCubicSmoothPoint k)
    (hv : v ∉ smallPrimes K 6) (f : TernaryCubic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discriminant v ≠ 0)
    (hν : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)) ≤ 1) :
    f.HasPoint :=
  cubicLocalSoluble_low_disc v hs (fun h => hv (Or.inl h)) f hf hd hν

/-- The actual integral vector and the scaled polynomial discriminant of
the level-three record. No condition on the cardinality of k is required. -/
theorem cubicLocalSoluble_scaled_low_disc (hs : FisherSillsCubicSmoothPoint k)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (a : Fin 10 → A)
    (hd : ternaryCubicDeltaStarData.eval a ≠ 0)
    (hν : localNatOrder v (ternaryCubicDeltaStarData.eval a) ≤ 1) :
    (TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ a)).HasPoint := by
  let f := TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ a)
  have hf : f.IsLocalIntegral v := by
    intro i
    rw [show f = TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ a) from rfl,
      TernaryCubic.coordinates_ofCoordinates]
    exact (a i).property
  have he : f.localIntegralCoeffs v hf = a := by
    funext i
    apply Subtype.ext
    change (TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ a)).coordinates i = (a i : LocalField v)
    rw [TernaryCubic.coordinates_ofCoordinates]
    rfl
  have h : ternaryCubicDeltaStarData.eval a ∉ localResidueIdeal v 2 := by
    rw [localResidueIdeal_iff]
    exact not_or.mpr ⟨hd,by omega⟩
  rw [ternaryCubicDeltaStar_eval] at h
  apply cubicSmoothPoint_lift v f hf
  rw [he]
  exact cubic_smooth_of_low_disc v hs hv a (fun h' => h (Ideal.mul_mem_left _ _ h'))

end SelmerRank
