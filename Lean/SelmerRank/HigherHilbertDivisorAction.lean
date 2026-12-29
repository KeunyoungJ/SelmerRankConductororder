import SelmerRank.HigherHilbertDivisor

/-! The involution and norm on the quadratic divisor group. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open CubicDivisor
variable {L : Type} [Field L] [NumberField L] (R : Finset (FinitePrime L))
variable {A : R → Type} [∀ w, CommGroup (A w)] (o : ∀ w, A w →* Multiplicative ℤ)

local notation "B" => quadraticDivisor R o
variable (τ : FinitePrime L → FinitePrime L) (hτ : Function.Involutive τ) (hR : ∀ w : R, τ w.val = w.val)
    (s : ∀ w, A w →* A w) (hs : ∀ w, (o w).comp (s w) = o w)

include hτ hR hs in
def quadraticAction : B →* B where
  toFun x := quadraticAssemble R o (fun w => quadraticExponent R o x (τ w))
    (hτ.injective.tendsto_cofinite.eventually (quadratic_exponent_cofinite R o x))
    (fun w => s w (quadraticComponent R o w x))
    (fun w => by rw [hR w,quadratic_exponent_component,←MonoidHom.comp_apply (o w) (s w),hs w])
  map_one' := by
    apply quadratic_divisor_ext R o
    · intro w
      rw [quadratic_exponent_assemble]
      exact (FractionalIdeal.count_one L (τ w)).trans (FractionalIdeal.count_one L w).symm
    · intro w
      change s w 1 = 1
      exact map_one _
  map_mul' x y := by
    apply quadratic_divisor_ext R o
    · intro w
      rw [quadratic_exponent_assemble,quadratic_exponent_mul,quadratic_exponent_mul,quadratic_exponent_assemble,
        quadratic_exponent_assemble]
    · intro w
      change s w (quadraticComponent R o w (x*y)) = s w (quadraticComponent R o w x) *
        s w (quadraticComponent R o w y)
      rw [map_mul,map_mul]

local notation "t" => quadraticAction R o τ hτ hR s hs

include hτ hR hs in
theorem quadratic_exponent_action (x : B) (w : FinitePrime L) :
    quadraticExponent R o (t x) w = quadraticExponent R o x (τ w) :=
  quadratic_exponent_assemble R o (fun w => quadraticExponent R o x (τ w))
    (hτ.injective.tendsto_cofinite.eventually (quadratic_exponent_cofinite R o x))
    (fun w => s w (quadraticComponent R o w x))
    (fun w => by rw [hR w,quadratic_exponent_component,←MonoidHom.comp_apply (o w) (s w),hs w]) w

include hτ hR hs in
theorem quadratic_component_action (x : B) (w : R) :
    quadraticComponent R o w (t x) = s w (quadraticComponent R o w x) := rfl

def quadraticProduct {C : Type} [CommGroup C] (u : C →* C) : C →* C where
  toFun := fun x => x * u x
  map_one' := by rw [map_one,one_mul]
  map_mul' := by intro x y; rw [map_mul]; ac_rfl

def quadraticDifference {C : Type} [CommGroup C] (u : C →* C) : C →* C where
  toFun := fun x => u x / x
  map_one' := by rw [map_one,div_self']
  map_mul' := by intro x y; rw [map_mul,mul_div_mul_comm]

include hτ hR hs in
theorem quadratic_action_twice (h₂ : ∀ w, Function.Involutive (s w)) (x : B) : t (t x) = x := by
  apply quadratic_divisor_ext R o
  · intro w
    rw [quadratic_exponent_action,quadratic_exponent_action,hτ]
  · intro w
    rw [quadratic_component_action,quadratic_component_action,h₂]

include hτ hR hs in
theorem quadratic_action_diagonal (f : ∀ w, Lˣ →* A w)
    (hf : ∀ w x, ordPrime L w.val x = (o w (f w x)).toAdd)
    (a : Lˣ →* Lˣ) (he : ∀ w x, ordPrime L w (a x) = ordPrime L (τ w) x)
    (hc : ∀ w x, f w (a x) = s w (f w x)) :
    (quadraticDiagonal R o f hf).comp a = (t).comp (quadraticDiagonal R o f hf) := by
  apply MonoidHom.ext
  intro x
  apply quadratic_divisor_ext R o
  · intro w
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,quadratic_exponent_action,
      quadratic_exponent_diagonal,quadratic_exponent_diagonal,he]
  · intro w
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,quadratic_component_action,
      quadratic_component_diagonal,quadratic_component_diagonal,hc]

end SelmerRank.HigherRecord

