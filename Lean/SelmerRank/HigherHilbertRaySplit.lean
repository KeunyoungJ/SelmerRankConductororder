import SelmerRank.HigherHilbertRayGenerate
import SelmerRank.HigherHilbertQuotient

/-! Split primes have signed norm label one. -/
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


open CubicRayClass

include hσ hS in
theorem prime_part_split_norm (v : FinitePrime K) (hv : v ∉ S)
    (hs : (primesAbove (K:=L) v).card = 2) (ha : Away S (prime v)) :
    ramifiedRay d h σ hσ P S hS (rayIntegral S (prime v) ha) ∈ (ramifiedNorm d h σ hσ P).range := by
  obtain ⟨w,hw⟩ : ∃ w : FinitePrime L, underPrime K w = v := over_exists v
  have ht := (quadratic_prime_card d h σ hσ w).mp (hw.symm ▸ hs)
  let g := fun u : FinitePrime L => if u = w then (1:ℤ) else 0
  have hg : ∀ᶠ u in cofinite, g u = 0 := by
    filter_upwards [eventually_cofinite_ne w] with u hu
    exact ite_eq_right hu
  have ho (u : ↥(ramified K (QuadraticField d h))) : g u.val = ((P u).order 1).toAdd := by
    rw [map_one,show g u.val = _ from ite_eq_right (show u.val ≠ w from fun he =>
      hv (hw ▸ (he ▸ hS u)))]
    rfl
  let y := quadraticAssemble R o g hg (fun _ => 1) ho
  refine ⟨y,(Subtype.ext ?_).symm⟩
  change ramifiedRayValue d h σ P S hS (rayIntegral S (prime v) ha) = y * t y
  apply quadratic_divisor_ext R o
  · intro u
    rw [ramified_ray_exponent,quadratic_exponent_mul]
    unfold ramifiedAction
    rw [quadratic_exponent_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
    unfold y
    rw [quadratic_exponent_assemble,quadratic_exponent_assemble]
    change FractionalIdeal.count K (underPrime K u) (v.asIdeal : NFFractionalIdeal K) = _
    rw [FractionalIdeal.count_maximal]
    by_cases he : underPrime K u = v
    · rcases quadratic_prime_orbit d h σ hσ w u (he.trans hw.symm) with rfl | rfl
      · simp [g,hw,ht]
      · simp [g,ht,quadratic_prime_twice d h σ hσ,transported_under,hw]
    · have hu : u ≠ w := fun h' => he (h' ▸ hw)
      have hu' : τ u ≠ w := fun h' => he (by rw [←transported_under σ u,h',hw])
      simp [g,Ne.symm he,hu,hu']
  · intro u
    rw [ramified_ray_component,map_mul]
    unfold ramifiedAction
    rw [quadratic_component_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
    unfold y
    rw [quadratic_component_assemble,map_one,mul_one]

include hσ hS in
theorem ramified_split_norm (v : FinitePrime K) (hv : v ∉ S)
    (hs : (primesAbove (K:=L) v).card = 2) (ha : Away S (prime v)) :
    ramifiedSignedRay d h σ hσ P S hS (rayIntegral S (prime v) ha) ∈ ramifiedNorms d h σ hσ P := by
  obtain ⟨y,hy⟩ := prime_part_split_norm d h σ hσ P S hS v hv hs ha
  refine (signed_norms_mem _ _ _ _).mpr ⟨1,y,?_⟩
  rw [map_one,one_mul,map_one]
  exact Prod.ext hy.symm rfl


variable (m : S → ℕ) (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)

include hσ in
theorem ramified_square_norm (x : (D).ker) :
    x^2 ∈ (ramifiedNorm d h σ hσ P).range := by
  refine ⟨x.val,Subtype.ext ?_⟩
  change x.val * t x.val = x.val ^ 2
  rw [show t x.val = x.val from div_eq_one.mp x.property,pow_two]

include hσ hS hm in
theorem ramified_index (hBW : BarroeroWidmerInput) :
    (ramifiedNorms d h σ hσ P).index = 2 := by
  refine le_antisymm ?_ (ramified_index_lower d h σ hσ P)
  apply signed_norms_upper S m _ _ _ hBW (quadraticField_finrank d h)
    (fun v => by specialize hm v; omega)
    (fun w hw => not_not.mp ((mem_ramified w).not.mp fun h' => hw (hS ⟨w,h'⟩)))
    (ramified_square_norm d h σ hσ P)
    (fun x => funext fun w => ?_)
    (ramifiedSignedRay d h σ hσ P S hS)
    (ramified_ray_principal d h σ hσ P S hS m hm)
    (ramified_ray_generate d h σ hσ P S hS m hm)
    (ramified_split_norm d h σ hσ P S hS)
  rw [Pi.pow_apply,Pi.one_apply]
  exact (show ∀ a : Multiplicative (ZMod 2), a^2 = 1 by decide) _

end SelmerRank.HigherRecord

