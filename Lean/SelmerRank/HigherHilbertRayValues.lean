import SelmerRank.HigherHilbertApprox
import SelmerRank.HigherHilbertIndex
import SelmerRank.HigherHilbertFixed
import SelmerRank.HigherHilbertTraceAction
import SelmerRank.CubicFixedDivisor

/-! Approximation of fixed ramified components and prescribed signs. -/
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
variable (S : Finset (FinitePrime K)) (hS : ∀ w : ↥(ramified K (QuadraticField d h)), underPrime K w.val ∈ S)

omit [NumberField (QuadraticField d h)] in
include hσ in
theorem ramified_sign_target (a : quadraticSigns d h → Multiplicative (ZMod 2)) :
    ∃ p : RealPlaces K → Bool, ∀ x : Kˣ, (∀ v : RealPlaces K,
      v.val.embedding_of_isReal v.property x.val < 0 ↔ p v = true) →
      quadraticSign d h x = a := by
  let p := fun v : RealPlaces K => if e : v.val ∈ quadraticSigns d h then
      decide ((a ⟨v.val,e⟩).toAdd = 1) else false
  refine ⟨p,fun x hx => ?_⟩
  funext w
  have hw : ¬ w.val.IsUnramifiedIn L := by simpa [quadraticSigns] using w.property
  obtain ⟨hr,hd⟩ := (quadratic_arch_ramified d h σ hσ w.val).mp hw
  have he := hx ⟨w.val,hr⟩
  simp only [p,dite_eq_left w.property,decide_eq_true_eq] at he
  apply Multiplicative.toAdd.injective
  change archHilbertBit w.val d x = (a w).toAdd
  rw [archHilbertBit_real w.val hr]
  simp only [he]
  rcases (show (a w).toAdd = 0 ∨ (a w).toAdd = 1 by
    generalize (a w).toAdd = z; revert z; decide) with h₀ | h₀ <;> simp [hd,h₀]

include hσ in
theorem ramified_place_target (x : (D).ker) (w : ↥(ramified K (QuadraticField d h))) :
    ∃ a : (LocalField (underPrime K w.val))ˣ, (P w).base a = quadraticComponent R o w x.val := by
  have hp : quadraticComponent R o w x.val ∈ (quadraticDifference (P w).action).ker := by
    change (P w).action (quadraticComponent R o w x.val) / quadraticComponent R o w x.val = 1
    rw [←quadratic_component_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
    rw [←map_div]
    change quadraticComponent R o w ((D) x.val) = 1
    rw [show D x.val = 1 from x.property,map_one]
  rw [(P w).fixed] at hp
  exact hp

include hσ in
theorem ramified_target_unique (w u : ↥(ramified K (QuadraticField d h)))
    (he : underPrime K w.val = underPrime K u.val) : w = u := by
  apply Subtype.ext
  rcases quadratic_prime_orbit d h σ hσ u.val w.val he with h'|h'
  · exact h'
  · exact h'.trans (quadratic_ramified_fixed d h σ u)


include hσ in
theorem ramified_target_exponent (x : (D).ker) (w u : FinitePrime L)
    (he : underPrime K w = underPrime K u) :
    quadraticExponent R o x.val w = quadraticExponent R o x.val u := by
  rcases quadratic_prime_orbit d h σ hσ u w he with h'|h'
  · rw [h']
  rw [h']
  have hv : t x.val = x.val := div_eq_one.mp x.property
  rw [←quadratic_exponent_action R o τ (quadratic_prime_twice d h σ hσ)
    (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
  exact congrArg (fun a => quadraticExponent R o a u) hv

include hσ in
theorem ramified_target_local (x : (D).ker) (v : FinitePrime K) :
    ∃ z : (LocalField v)ˣ, (∀ w : FinitePrime L, underPrime K w = v → w ∉ R →
        (localOrder v z).toAdd = quadraticExponent R o x.val w) ∧
      (∀ w : ↥(ramified K (QuadraticField d h)), ∀ e : underPrime K w.val = v,
        (P w).base (e.symm ▸ z) = quadraticComponent R o w x.val) := by
  by_cases hv : ∃ w : ↥(ramified K (QuadraticField d h)), underPrime K w.val = v
  · obtain ⟨w,rfl⟩ := hv
    obtain ⟨a,ha⟩ := ramified_place_target d h σ hσ P x w
    refine ⟨a,fun u hu hn => ?_,fun u hu => ?_⟩
    · rcases quadratic_prime_orbit d h σ hσ w.val u hu with h'|h'
      · exact (hn (h' ▸ w.property)).elim
      · exact (hn ((h'.trans (quadratic_ramified_fixed d h σ w)) ▸ w.property)).elim
    · obtain rfl := ramified_target_unique d h σ hσ u w hu
      exact ha
  · obtain ⟨w,hw⟩ : ∃ w : FinitePrime L, underPrime K w = v := over_exists v
    let n := quadraticExponent R o x.val w
    refine ⟨finiteUnitsMap v (globalUniformizer v)^n,fun u hu _ => ?_,
      fun u hu => (hv ⟨u,hu⟩).elim⟩
    change -(localValuation v _).log = _
    rw [hilbert_uniformizer_value,WithZero.log_exp,neg_neg]
    exact ramified_target_exponent d h σ hσ P x w u (hw.trans hu.symm)


variable (m : S → ℕ) (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)

include hσ hS hm in
theorem ramified_target (x : (D).ker) (a : quadraticSigns d h → Multiplicative (ZMod 2)) :
    ∃ y : Kˣ, quadraticSign d h y = a ∧
      (∀ w : ↥(ramified K (QuadraticField d h)),
        (P w).base (finiteUnitsMap (underPrime K w.val) y) = quadraticComponent R o w x.val) ∧
      ∀ w : FinitePrime L, underPrime K w ∈ S → w ∉ R →
        ordPrime K (underPrime K w) y = quadraticExponent R o x.val w := by
  choose z hz using fun v : S => ramified_target_local d h σ hσ P x v.val
  obtain ⟨p,hp⟩ := ramified_sign_target d h σ hσ a
  obtain ⟨y,hy,hs⟩ := ray_approx S m (fun v => by specialize hm v; omega) z p
  refine ⟨y,hp y hs,fun w => ?_,fun w hw hn => ?_⟩
  · let v : S := ⟨underPrime K w.val,hS w⟩
    have hb : (P w).base (finiteUnitsMap (underPrime K w.val) y / z v) = 1 := by
      apply (P w).congruence
      rw [Units.val_div_eq_div_val]
      exact (hy v).trans (residueThreshold_antitone (hm v))
    rw [map_div,div_eq_one] at hb
    exact hb.trans ((hz v).2 w rfl)
  · let v : S := ⟨underPrime K w,hw⟩
    have hb := hilbert_one_near v.val (m v) (by specialize hm v; omega) _ (hy v)
    have hc : localOrder v.val (finiteUnitsMap v.val y / z v) = 1 := by
      apply Multiplicative.toAdd.injective
      change -(localValuation v.val _).log = 0
      rw [Units.val_div_eq_div_val]
      rw [hb,WithZero.log_one,neg_zero]
    rw [map_div,div_eq_one] at hc
    rw [←local_order_global]
    exact (congrArg Multiplicative.toAdd hc).trans ((hz v).1 w rfl hn)

end SelmerRank.HigherRecord

