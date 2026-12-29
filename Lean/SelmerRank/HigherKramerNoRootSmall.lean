import SelmerRank.HigherKramerTrivialDelta
import SelmerRank.HigherKramerNonrootInertia
import SelmerRank.HigherPotentialThree

/-! For zero Swan conductor at three and no rational root, the discriminant
order is even and a bad model has conductor exponent two. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerNoRootSmallChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_no_root_small (hC : LocalConductorInput K)
    (hv : residueCharacteristic v = 3) (h₂ : (2:LocalResidue v) ≠ 0)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
    (p : LocalIntegers v × LocalIntegers v) (hd : (localEquation v p).Δ ≠ 0)
    (hf : localConductorExponent v hC (localEquation v p) = 1 ∨
      localConductorExponent v hC (localEquation v p) = 2)
    (hn : ∀ z : F, z^3+(p.1:F)*z+(p.2:F) ≠ 0) :
    (quadraticNormDimension d h (localEquation v p) : ZMod 2) =
      (localConductorExponent v hC (localEquation v p) : ZMod 2) +
        (completionOrder v (localEquation v p).Δ : ZMod 2) := by
  let W := localEquation v p
  obtain ⟨C,hc⟩ := W.exists_isMinimal (LocalIntegers v)
  have he := (localConductorExponent_spec v hC W hd).1.2 C hc
  let := hc
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (W := C • W) (LocalIntegers v) with hg|hm|ha
  · change localConductorExponent v hC W = 1 ∨ localConductorExponent v hC W = 2 at hf
    exact ((by omega : localConductorExponent v hC W ≠ 0) (he.1 hg)).elim
  · have hΔ : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
    have hp : 1 < w (W.c₄^3/W.Δ) := by
      rw [←(local_potential_change v W C).1,map_div₀,map_pow,
        (localValuation_eq_one_iff v _).mpr hm.multiplicativeReduction,one_pow,
        lt_div_iff₀ ((w).pos_iff.mpr hΔ),one_mul]
      exact (localValuation_lt_one_iff v _).mpr hm.badReduction
    obtain ⟨P,hP,ht⟩ := potential_three_torsion v W hv hd hp
    cases P with
    | zero => exact (hP rfl).elim
    | some x y hxy =>
      have h₁ := swan_two_root W x y hxy ht
      exfalso
      apply hn x
      simp [W,localEquation,swanShiftT,b₂,b₄,b₆] at h₁
      linear_combination h₁/4
  obtain ⟨s,hs,hs'⟩ := he.2.2 ha
  have h₀ : s = 0 := by change localConductorExponent v hC W = 1 ∨ localConductorExponent v hC W = 2 at hf; omega
  rw [h₀] at hs hs'
  have hi := kramer_nonroot_inertia v hv p.1 p.2 hd hn hs
  have hf' := swan_trivial_delta v W hv hd (localEquation_integral v p) hi
  have hq : quadraticNormDimension d h W = 0 := kramer_odd_nonroot_norm v d h p.1 p.2 hd hn h₂
  change (quadraticNormDimension d h W : ZMod 2) =
    (localConductorExponent v hC W : ZMod 2) + (completionOrder v W.Δ : ZMod 2)
  rw [hq,hs',show (completionOrder v W.Δ : ZMod 2) = 0 from
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf']
  decide

end SelmerRank.HigherRecord

