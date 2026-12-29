import SelmerRank.HigherHilbertRay
import SelmerRank.HigherHilbertFixed
import SelmerRank.HigherHilbertTraceAction
import SelmerRank.CubicFixedDivisor

/-! Positive generators give principal representatives in the signed quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "r" => quadraticRoot d h
local notation "i" => algebraMap K L

open CubicDivisor CubicIdealSeries
local notation "R" => ramified K L

variable (P : ∀ w : ↥(ramified K (QuadraticField d h)), QuadraticPlace d h σ w)
local notation "o" => fun w : R => QuadraticPlace.order (P w)
local notation "s" => fun w : R => QuadraticPlace.action (P w)
local notation "f" => fun w : R => QuadraticPlace.diag (P w)
local notation "B" => quadraticDivisor R o

local notation "t" => ramifiedAction d h σ hσ P
local notation "N" => quadraticProduct t
local notation "D" => quadraticDifference t
variable (S : Finset (FinitePrime K)) (hS : ∀ w : ↥(ramified K (QuadraticField d h)), underPrime K w.val ∈ S)

variable (m : S → ℕ) (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)

def rayUnit (a : 𝓞 K) (ha : a ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap (𝓞 K) K a)
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha)

include hS hm in
theorem ramified_positive_component (a : 𝓞 K) (ha : rayPositive (rayModulus S m) a)
    (w : ↥(ramified K (QuadraticField d h))) :
    (P w).base (finiteUnitsMap (underPrime K w.val) (rayUnit a ha.1)) = 1 := by
  let v : S := ⟨underPrime K w.val,hS w⟩
  have hb : a - 1 ∈ (rayModulus S m).val := Ideal.Quotient.eq.mp (ha.2.1.trans (map_one _).symm)
  have hh := (v.val.intValuation_le_pow_iff_mem _ (m v)).mpr (ray_modulus_le S m v hb)
  rw [←v.val.valuation_of_algebraMap (K:=K),←localValuation_algebraMap] at hh
  change localValuation v.val (algebraMap K _ (algebraMap (𝓞 K) K (a-1))) ≤ _ at hh
  rw [map_sub (algebraMap (𝓞 K) K),map_one,
    map_sub (algebraMap K (LocalField v.val)),map_one] at hh
  exact (P w).congruence _ (hh.trans (residueThreshold_antitone (hm v)))

omit [NumberField (QuadraticField d h)] in
theorem quadratic_sign_positive (a : 𝓞 K) (ha : rayPositive (rayModulus S m) a) :
    quadraticSign d h (rayUnit a ha.1) = 1 := by
  funext v
  apply Multiplicative.toAdd.injective
  change archHilbertBit v.val d (rayUnit a ha.1) = 0
  by_cases hr : v.val.IsReal
  · have hp := ha.2.2 ⟨v.val,hr⟩
    change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K a)).1 ⟨v.val,hr⟩ at hp
    rw [mixedEmbedding_apply_isReal] at hp
    rw [archHilbertBit_real v.val hr,ite_eq_right]
    exact fun h' => hp.not_gt h'.2
  · exact archHilbertBit_complex v.val (not_isReal_iff_isComplex.mp hr) d _

include hσ hS hm in
theorem ramified_ray_principal :
    rayPrincipal S (rayModulus S m) ≤
      (ramifiedNorms d h σ hσ P).comap (ramifiedSignedRay d h σ hσ P S hS) := by
  rintro x ⟨a,b,ha,hb,he⟩
  let u := rayUnit a ha.1 / rayUnit b hb.1
  refine (signed_norms_mem _ _ _ _).mpr ⟨u,1,?_⟩
  rw [map_one,mul_one]
  apply Prod.ext
  · apply Subtype.ext
    change ramifiedRayValue d h σ P S hS x = (ramifiedBase d h σ hσ P u).val
    apply quadratic_divisor_ext R o
    · intro w
      rw [ramified_ray_exponent,ramified_base_exponent]
      have h₁ : (CubicDivisor.singleton K u).val = x.val.val := by
        have h₂ : (CubicDivisor.singleton K (rayUnit a ha.1)).val =
            (CubicDivisor.singleton K (rayUnit b hb.1)).val * x.val.val := by
          rw [FractionalIdeal.coeIdeal_span_singleton,FractionalIdeal.coeIdeal_span_singleton] at he
          exact he
        unfold u
        rw [map_div,div_eq_mul_inv,Units.val_mul,h₂,mul_comm _ x.val.val,mul_assoc]
        change _ * ((CubicDivisor.singleton K (rayUnit b hb.1)) * (CubicDivisor.singleton K (rayUnit b hb.1))⁻¹).val = _
        rw [mul_inv_cancel,Units.val_one,mul_one]
      rw [ordPrime_eq_count]
      change _ = _ * FractionalIdeal.count K _ (CubicDivisor.singleton K u).val
      rw [h₁]
      by_cases hw : w ∈ R
      · rw [x.property (underPrime K w) (hS ⟨w,hw⟩),mul_zero]
      · rw [show w.asIdeal.ramificationIdx (𝓞 K) = 1 from not_not.mp
          (mt (mem_ramified (K:=K) w).mpr hw)]
        simp
    · intro w
      rw [ramified_ray_component,ramified_base_component]
      unfold u
      rw [map_div,map_div,ramified_positive_component d h σ P S hS m hm a ha w,
        ramified_positive_component d h σ P S hS m hm b hb w,div_self']
  · change 1 = quadraticSign d h u
    unfold u
    rw [map_div,quadratic_sign_positive d h S m a ha,quadratic_sign_positive d h S m b hb,div_self']

end SelmerRank.HigherRecord

