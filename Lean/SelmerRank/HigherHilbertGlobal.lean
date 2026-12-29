import SelmerRank.HigherHilbertRamFactor
import SelmerRank.HigherHilbertFixed
import SelmerRank.HigherHilbertTraceAction
import SelmerRank.CubicFixedDivisor

/-! The divisor group and its adjusted norm quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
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

def ramifiedDiagonal : Lˣ →* B :=
  quadraticDiagonal R o f (fun w => (P w).order_diag)

include hσ in
def ramifiedAction : B →* B :=
  quadraticAction R o τ (quadratic_prime_twice d h σ hσ)
    (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)

local notation "t" => ramifiedAction d h σ hσ P
local notation "N" => quadraticProduct t
local notation "D" => quadraticDifference t
local notation "j" => ramifiedDiagonal d h σ P

include hσ in
theorem ramified_action_diagonal :
    (j).comp (Units.map σ.toRingEquiv.toMonoidHom) = (t).comp j :=
  quadratic_action_diagonal _ _ _ _ _ _ _ _ _ _ (quadratic_order_transport d h σ)
    (fun w => (P w).action_diag)

include hσ in
theorem ramified_norm_diagonal : (j).comp (hilbertNorm d h σ) = (N).comp j := by
  apply MonoidHom.ext
  intro x
  change j (x * Units.map σ.toRingEquiv.toMonoidHom x) = j x * t (j x)
  rw [map_mul,← MonoidHom.comp_apply,ramified_action_diagonal d h σ hσ P]
  rfl

include hσ in
theorem ramified_difference_diagonal : (j).comp (hilbertDiff d h σ) = (D).comp j := by
  apply MonoidHom.ext
  intro x
  change j (Units.map σ.toRingEquiv.toMonoidHom x / x) = t (j x) / j x
  rw [map_div,← MonoidHom.comp_apply,ramified_action_diagonal d h σ hσ P]
  rfl

include hσ in
theorem ramified_norm_fixed : (N).range ≤ (D).ker :=
  quadratic_divisor_norm_fixed _ _ _ _ _ _ _ (fun w => (P w).action_twice)

include hσ in
theorem ramified_exact : (N).ker = (D).range :=
  quadratic_divisor_exact _ _ _ _ _ _ _ (fun w => (P w).action_twice) (fun w => (P w).exactness)

include hσ in
def ramifiedBase : Kˣ →* (D).ker :=
  quadraticFixedBase d h σ hσ j D (ramified_difference_diagonal d h σ hσ P)

include hσ in
def ramifiedNorm : B →* (D).ker :=
  quadraticFixedNorm N D (ramified_norm_fixed d h σ hσ P)

include hσ in
def ramifiedNorms : Subgroup ((D).ker × ((quadraticSigns d h) → Multiplicative (ZMod 2))) :=
  signedNorms (ramifiedBase d h σ hσ P) (ramifiedNorm d h σ hσ P) (quadraticSign d h)

include hσ in
theorem ramified_index_lower : 2 ≤ (ramifiedNorms d h σ hσ P).index := by
  obtain ⟨hi,hu,hj⟩ := quadratic_diagonal_index R o f
    (fun w => (P w).order_diag) (fun w => (P w).finite)
  apply quadratic_signed_lower d h σ hσ j N D (quadraticSign d h) hi _ _
    _ (ramified_norm_diagonal d h σ hσ P) (ramified_difference_diagonal d h σ hσ P)
    (ramified_norm_fixed d h σ hσ P) (ramified_exact d h σ hσ P)
    (quadratic_sign_norm d h σ hσ) (quadratic_sign_size d h)
  · rw [CubicNormIndex.integralUnits_range]
    exact hu
  · rw [CubicNormIndex.integralUnits_range]
    exact hj
  · rintro _ ⟨x,hx,rfl⟩
    change j (Units.map σ.toRingEquiv.toMonoidHom x) = 1
    rw [←MonoidHom.comp_apply,ramified_action_diagonal d h σ hσ P,MonoidHom.comp_apply,
      show j x = 1 from hx,map_one]

include hσ in
theorem ramified_base_exponent (x : Kˣ) (w : FinitePrime L) :
    quadraticExponent R o (ramifiedBase d h σ hσ P x).val w =
      (w.asIdeal.ramificationIdx (𝓞 K):ℤ) * ordPrime K (underPrime K w) x := by
  change quadraticExponent R o (j (Units.map (i).toMonoidHom x)) w = _
  unfold ramifiedDiagonal
  rw [quadratic_exponent_diagonal,base_order]

include hσ in
theorem ramified_base_component (x : Kˣ) (w : R) :
    quadraticComponent R o w (ramifiedBase d h σ hσ P x).val =
      (P w).base (finiteUnitsMap (underPrime K w.val) x) :=
  (P w).base_diag x

end SelmerRank.HigherRecord

