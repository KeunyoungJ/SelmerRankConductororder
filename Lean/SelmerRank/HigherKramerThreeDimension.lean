import SelmerRank.HigherKramerThreePositive
import SelmerRank.HigherKramerThreeNoRoot

/-! The odd-place norm parity follows directly when the conductor
exponent exceeds two. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerThreeDimensionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_three_dimension (hC : LocalConductorInput K)
    (hv : residueCharacteristic v = 3) (h₂ : (2:LocalResidue v) ≠ 0)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
    (p : LocalIntegers v × LocalIntegers v) (hd : (localEquation v p).Δ ≠ 0)
    (hf : 2 < localConductorExponent v hC (localEquation v p)) :
    (quadraticNormDimension d h (localEquation v p) : ZMod 2) =
      (localConductorExponent v hC (localEquation v p) : ZMod 2) +
      (completionOrder v (localEquation v p).Δ : ZMod 2) := by
  let W := localEquation v p
  obtain ⟨C,hc⟩ := W.exists_isMinimal (LocalIntegers v)
  have he := (localConductorExponent_spec v hC W hd).1.2 C hc
  let := hc
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (W := C • W) (LocalIntegers v) with hg|hm|ha
  · exact (hf.not_ge (by rw [he.1 hg]; decide)).elim
  · exact (hf.not_ge (by rw [he.2.1 hm]; decide)).elim
  obtain ⟨s,hs,hs'⟩ := he.2.2 ha
  have hp : 0 < s := by
    change 2 < localConductorExponent v hC W at hf
    omega
  have h₁ := swan_three_positive_parity v W hv hd (localEquation_integral v p) s hp hs
  have h₂' := kramer_odd_nonroot_norm v d h p.1 p.2 hd
    (kramer_three_no_root v hv p.1 p.2 hd s hp hs) h₂
  change quadraticNormDimension d h W = 0 at h₂'
  change (quadraticNormDimension d h W : ZMod 2) =
    (localConductorExponent v hC W : ZMod 2) + (completionOrder v W.Δ : ZMod 2)
  rw [h₂']
  rw [hs']
  rw [←h₁]
  simp [show (2:ZMod 2) = 0 by decide,←two_mul]

end SelmerRank.HigherRecord

