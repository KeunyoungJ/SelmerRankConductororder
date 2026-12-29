import SelmerRank.HigherHilbertRay

/-! The contribution of a given finite prime to a fixed divisor. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter InfinitePlace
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

def primePartValue (v : FinitePrime K) (x : B) : B :=
  quadraticAssemble R o (fun w => if underPrime K w = v then quadraticExponent R o x w else 0)
    ((quadratic_exponent_cofinite R o x).mono fun w hw => by simp [hw])
    (fun w => if underPrime K w.val = v then quadraticComponent R o w x else 1)
    (fun w => by
      by_cases hw : underPrime K w.val = v
      · rw [ite_eq_left hw,ite_eq_left hw,quadratic_exponent_component]
      · rw [ite_eq_right hw,ite_eq_right hw,map_one]
        rfl)

theorem prime_part_exponent (v : FinitePrime K) (x : B) (w : FinitePrime L) :
    quadraticExponent R o (primePartValue d h σ P v x) w =
      if underPrime K w = v then quadraticExponent R o x w else 0 := by
  unfold primePartValue
  rw [quadratic_exponent_assemble]

theorem prime_part_component (v : FinitePrime K) (x : B) (w : ↥(ramified K (QuadraticField d h))) :
    quadraticComponent R o w (primePartValue d h σ P v x) =
      if underPrime K w.val = v then quadraticComponent R o w x else 1 := rfl

include hσ in
theorem prime_part_fixed (v : FinitePrime K) (x : (D).ker) :
    primePartValue d h σ P v x.val ∈ (D).ker := by
  change t _ / _ = 1
  rw [div_eq_one]
  have hv : t x.val = x.val := div_eq_one.mp x.property
  apply quadratic_divisor_ext R o
  · intro w
    unfold ramifiedAction
    rw [quadratic_exponent_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed),
      prime_part_exponent,prime_part_exponent,transported_under σ]
    rw [←quadratic_exponent_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
    exact congrArg (fun a => if underPrime K w = v then quadraticExponent R o a w else 0) hv
  · intro w
    unfold ramifiedAction
    rw [quadratic_component_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed),prime_part_component,
      apply_ite (s w),map_one]
    rw [←quadratic_component_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
    exact congrArg (fun a => if underPrime K w.val = v then quadraticComponent R o w a else 1) hv

include hσ in
def primePart (v : FinitePrime K) : (D).ker →* (D).ker where
  toFun x := ⟨primePartValue d h σ P v x.val,prime_part_fixed d h σ hσ P v x⟩
  map_one' := by
    apply Subtype.ext
    apply quadratic_divisor_ext R o
    · intro w
      rw [prime_part_exponent]
      change (if _ then FractionalIdeal.count L w 1 else 0) = FractionalIdeal.count L w 1
      simp [FractionalIdeal.count_one]
    · intro w
      change quadraticComponent R o w (primePartValue d h σ P v 1) = quadraticComponent R o w 1
      rw [prime_part_component,map_one]
      simp
  map_mul' x y := by
    apply Subtype.ext
    apply quadratic_divisor_ext R o
    · intro w
      change quadraticExponent R o (primePartValue d h σ P v (x.val*y.val)) w =
        quadraticExponent R o (primePartValue d h σ P v x.val * primePartValue d h σ P v y.val) w
      rw [prime_part_exponent,quadratic_exponent_mul R o (primePartValue d h σ P v x.val),
        prime_part_exponent,prime_part_exponent]
      change (if _ then quadraticExponent R o (x.val*y.val) w else 0) = _
      rw [quadratic_exponent_mul]
      split <;> simp
    · intro w
      change quadraticComponent R o w (primePartValue d h σ P v (x.val*y.val)) =
        quadraticComponent R o w (primePartValue d h σ P v x.val * primePartValue d h σ P v y.val)
      rw [prime_part_component,map_mul (quadraticComponent R o w) (primePartValue d h σ P v x.val),
        prime_part_component,prime_part_component]
      change (if _ then quadraticComponent R o w (x.val*y.val) else 1) = _
      rw [map_mul]
      split <;> simp


include hσ in
theorem prime_part_prod (x : (D).ker) (T : Finset (FinitePrime K))
    (hT : ∀ w : FinitePrime L, quadraticExponent R o x.val w ≠ 0 → underPrime K w ∈ T)
    (hR : ∀ w : ↥(ramified K (QuadraticField d h)), underPrime K w.val ∈ T) :
    ∏ v ∈ T, primePart d h σ hσ P v x = x := by
  apply Subtype.ext
  apply quadratic_divisor_ext R o
  · intro w
    change FractionalIdeal.count L w (quadraticForget R o ((D).ker.subtype (∏ v ∈ T,
      primePart d h σ hσ P v x))).val = _
    rw [map_prod,map_prod]
    change FractionalIdeal.count L w ((Units.coeHom _) (∏ v ∈ T,quadraticForget R o
      ((D).ker.subtype (primePart d h σ hσ P v x)))) = _
    have he : ∀ v ∈ T, (Units.coeHom _) (quadraticForget R o
      ((D).ker.subtype (primePart d h σ hσ P v x))) ≠ 0 := fun _ _ => Units.ne_zero _
    rw [map_prod,FractionalIdeal.count_prod L w T _ he]
    change ∑ v ∈ T, quadraticExponent R o (primePartValue d h σ P v x.val) w = _
    rw [Finset.sum_eq_single (underPrime K w),prime_part_exponent,ite_eq_left rfl]
    · intro v _ hv
      rw [prime_part_exponent,ite_eq_right (Ne.symm hv)]
    · intro hw
      rw [prime_part_exponent,ite_eq_left rfl]
      exact not_not.mp (mt (hT w) hw)
  · intro w
    change quadraticComponent R o w ((D).ker.subtype (∏ v ∈ T,primePart d h σ hσ P v x)) = _
    rw [map_prod,map_prod,Finset.prod_eq_single_of_mem _ (hR w)]
    · change quadraticComponent R o w (primePartValue d h σ P _ _) = _
      rw [prime_part_component,ite_eq_left rfl]
    · intro v _ hv
      change quadraticComponent R o w (primePartValue d h σ P v x.val) = _
      rw [prime_part_component,ite_eq_right (Ne.symm hv)]

end SelmerRank.HigherRecord

