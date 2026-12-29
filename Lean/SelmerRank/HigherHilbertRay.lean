import SelmerRank.HigherHilbertGlobal
import SelmerRank.HigherHilbertFixed
import SelmerRank.HigherHilbertTraceAction
import SelmerRank.CubicFixedDivisor

/-! The fixed divisor represented by a fractional ideal prime to a given set. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter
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

include hS in
theorem ramified_ray_order (x : rayIdeals S) (w : ↥(ramified K (QuadraticField d h))) :
    FractionalIdeal.count K (underPrime K w.val) x.val.val = ((P w).order 1).toAdd := by
  rw [map_one]
  exact x.property (underPrime K w.val) (hS w)

include hS in
def ramifiedRayValue (x : rayIdeals S) : B := by
  have hc : Tendsto (fun w : FinitePrime L => underPrime K w) cofinite cofinite := cofinite_under
  have hf : ∀ᶠ v in cofinite, FractionalIdeal.count K v x.val.val = 0 := FractionalIdeal.finite_factors _
  exact quadraticAssemble R o (fun w => FractionalIdeal.count K (underPrime K w) x.val.val)
    (hc.eventually hf) (fun _ => 1) (ramified_ray_order d h σ P S hS x)

include hS in
theorem ramified_ray_exponent (x : rayIdeals S) (w : FinitePrime L) :
    quadraticExponent R o (ramifiedRayValue d h σ P S hS x) w =
      FractionalIdeal.count K (underPrime K w) x.val.val := by
  unfold ramifiedRayValue
  rw [quadratic_exponent_assemble]

include hS in
theorem ramified_ray_component (x : rayIdeals S) (w : ↥(ramified K (QuadraticField d h))) :
    quadraticComponent R o w (ramifiedRayValue d h σ P S hS x) = 1 := rfl

include hσ hS in
theorem ramified_ray_fixed (x : rayIdeals S) :
    ramifiedRayValue d h σ P S hS x ∈ (D).ker := by
  change t _ / _ = 1
  rw [div_eq_one]
  apply quadratic_divisor_ext R o
  · intro w
    unfold ramifiedAction
    rw [quadratic_exponent_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed),ramified_ray_exponent,ramified_ray_exponent,
      transported_under σ]
  · intro w
    unfold ramifiedAction
    rw [quadratic_component_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed),ramified_ray_component,map_one]

include hσ hS in
def ramifiedRay : rayIdeals S →* (D).ker where
  toFun x := ⟨ramifiedRayValue d h σ P S hS x,ramified_ray_fixed d h σ hσ P S hS x⟩
  map_one' := by
    apply Subtype.ext
    change ramifiedRayValue d h σ P S hS 1 = 1
    apply quadratic_divisor_ext R o
    · intro w
      rw [ramified_ray_exponent]
      exact (FractionalIdeal.count_one K _).trans (FractionalIdeal.count_one L _).symm
    · intro w
      exact ramified_ray_component d h σ P S hS _ _
  map_mul' x y := by
    apply Subtype.ext
    change ramifiedRayValue d h σ P S hS (x*y) =
      ramifiedRayValue d h σ P S hS x * ramifiedRayValue d h σ P S hS y
    apply quadratic_divisor_ext R o
    · intro w
      rw [quadratic_exponent_mul,ramified_ray_exponent,ramified_ray_exponent,ramified_ray_exponent]
      exact FractionalIdeal.count_mul K _ x.val.ne_zero y.val.ne_zero
    · intro w
      rw [map_mul,ramified_ray_component,ramified_ray_component,ramified_ray_component,mul_one]

include hσ hS in
def ramifiedSignedRay : rayIdeals S →* (D).ker × ((quadraticSigns d h) → Multiplicative (ZMod 2)) :=
  (ramifiedRay d h σ hσ P S hS).prod 1

end SelmerRank.HigherRecord

