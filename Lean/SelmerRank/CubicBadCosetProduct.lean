import SelmerRank.ActualBadCosetProducts
import SelmerRank.TernaryCubicDiscriminantNormalization
import SelmerRank.TernaryCubicLocalCoset

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def globalCubicLocalModel (x : Fin 10→𝓞 K) (v : FinitePrime K) : TernaryCubic (LocalField v) :=
  TernaryCubic.ofCoordinates (fun i=>(algebraMap (𝓞 K) (LocalIntegers v) (x i):LocalField v))

theorem globalCubicLocalModel_integral (x : Fin 10→𝓞 K) (v : FinitePrime K) :
    (globalCubicLocalModel x v).IsLocalIntegral v := by
  intro i
  rw [globalCubicLocalModel,TernaryCubic.coordinates_ofCoordinates]
  exact (algebraMap (𝓞 K) (LocalIntegers v) (x i)).property

theorem globalCubicLocalModel_integralCoeffs (x : Fin 10→𝓞 K) (v : FinitePrime K) :
    (globalCubicLocalModel x v).localIntegralCoeffs v (globalCubicLocalModel_integral x v)=
      fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i) := by
  funext i
  apply Subtype.ext
  change (globalCubicLocalModel x v).coordinates i=_
  rw [globalCubicLocalModel,TernaryCubic.coordinates_ofCoordinates]

theorem cubicBadOrder_local_bound (x : Fin 10→𝓞 K) (hx : ternaryCubicDeltaStarData.eval x≠0)
    (v : FinitePrime K) (hv : v∈idealPrimeSupport (ternaryCubicDeltaStarData.badIdeal x)) :
    let f := globalCubicLocalModel x v
    f.discriminant v≠0 ∧
      localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v (globalCubicLocalModel_integral x v)))≤
        ternaryCubicDeltaStarData.badOrder x v := by
  let a := fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)
  let f := globalCubicLocalModel x v
  have he := ternaryCubicDeltaStarData.local_eval_ne_zero x hx v
  change ternaryCubicDeltaStarData.eval a≠0 at he
  rw [ternaryCubicDeltaStar_eval] at he
  have h := (mul_ne_zero_iff.mp he).2
  refine ⟨?_,?_⟩
  · rw [← f.localIntegralDiscriminant_map v (globalCubicLocalModel_integral x v),
      globalCubicLocalModel_integralCoeffs]
    exact fun hz=>h (Subtype.ext hz)
  · rw [globalCubicLocalModel_integralCoeffs,ternaryCubicDeltaStarData.badOrder_eq_localNatOrder x hx v hv]
    change localNatOrder v (ternaryCubicDiscriminant a)≤localNatOrder v (ternaryCubicDeltaStarData.eval a)
    rw [ternaryCubicDeltaStar_eval,localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero_iff.mp he).1 h]
    omega

theorem cubicBadCosetProduct_bound (hInv : ∀ v : FinitePrime K,FisherCubicDiscriminantInvariant v)
    (x : Fin 10→𝓞 K) (hx : ternaryCubicDeltaStarData.eval x≠0) :
    Finite (∀ v : idealPrimeSupport (ternaryCubicDeltaStarData.badIdeal x),
      admissibleCubicCosets v.val (globalCubicLocalModel x v.val)) ∧
    (Nat.card (∀ v : idealPrimeSupport (ternaryCubicDeltaStarData.badIdeal x),
      admissibleCubicCosets v.val (globalCubicLocalModel x v.val)):ℝ)≤
      ((ternaryCubicDeltaStarData.badIdeal x).val.absNorm:ℝ)^36 := by
  apply badIdeal_localCosets_product (C:=36) ternaryCubicDeltaStarData x
    (fun v=>↥(admissibleCubicCosets v (globalCubicLocalModel x v)))
  intro v hv
  obtain ⟨hd,hn⟩ := cubicBadOrder_local_bound x hx v hv
  obtain ⟨hfin,hcard⟩ := admissibleCubicCosets_bound v (hInv v) (globalCubicLocalModel x v)
    (globalCubicLocalModel_integral x v) hd
  refine ⟨hfin,hcard.trans ?_⟩
  exact Nat.pow_le_pow_right (by have hp := primeNorm_pos v; change (0:ℝ)<(v.asIdeal.absNorm:ℝ) at hp; exact_mod_cast hp) (Nat.mul_le_mul_left 36 hn)

end SelmerRank
