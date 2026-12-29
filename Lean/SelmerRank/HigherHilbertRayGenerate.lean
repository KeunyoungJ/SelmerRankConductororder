import SelmerRank.HigherHilbertRayValues

/-! Every fixed signed divisor is represented modulo principal divisors by a ray ideal. -/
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


include hσ hS in
theorem ramified_ray_preimage (x : (D).ker)
    (he : ∀ w, underPrime K w ∈ S → quadraticExponent R o x.val w = 0)
    (hc : ∀ w : ↥(ramified K (QuadraticField d h)), quadraticComponent R o w x.val = 1) :
    ∃ y : rayIdeals S, ramifiedRay d h σ hσ P S hS y = x := by
  choose p hp using fun v : FinitePrime K => (show ∃ w : FinitePrime L, underPrime K w = v from over_exists v)
  let g := fun v => quadraticExponent R o x.val (p v)
  have hi : Function.Injective p := Function.LeftInverse.injective hp
  have hg : ∀ᶠ v in cofinite, g v = 0 :=
    hi.tendsto_cofinite.eventually (quadratic_exponent_cofinite R o x.val)
  let I := Units.mk0 (∏ᶠ v : FinitePrime K,(v.asIdeal : NFFractionalIdeal K)^g v)
    (finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))
  have hI : ∀ v, FractionalIdeal.count K v I.val = g v := fun v => FractionalIdeal.count_finprod K v g hg
  refine ⟨⟨I,fun v hv => (hI v).trans (he (p v) ((hp v).symm ▸ hv))⟩,Subtype.ext ?_⟩
  apply quadratic_divisor_ext R o
  · intro w
    rw [show (ramifiedRay d h σ hσ P S hS _).val = ramifiedRayValue d h σ P S hS _ from rfl,
      ramified_ray_exponent]
    exact (hI _).trans (ramified_target_exponent d h σ hσ P x _ w (hp _))
  · intro w
    exact (ramified_ray_component d h σ P S hS _ w).trans (hc w).symm


variable (m : S → ℕ) (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)

include hσ hS hm in
theorem ramified_ray_generate (p : (D).ker × (quadraticSigns d h → Multiplicative (ZMod 2))) :
    ∃ x : rayIdeals S, p / ramifiedSignedRay d h σ hσ P S hS x ∈ ramifiedNorms d h σ hσ P := by
  obtain ⟨y,hy,hc,he⟩ := ramified_target d h σ hσ P S hS m hm p.1 p.2
  let z := p.1 / ramifiedBase d h σ hσ P y
  have hz (w : ↥(ramified K (QuadraticField d h))) : quadraticComponent R o w z.val = 1 := by
    change quadraticComponent R o w (p.1.val / (ramifiedBase d h σ hσ P y).val) = 1
    rw [map_div,ramified_base_component,hc,div_self']
  have hz' (w : FinitePrime L) (hw : underPrime K w ∈ S) : quadraticExponent R o z.val w = 0 := by
    by_cases h' : w ∈ R
    · rw [quadratic_exponent_component R o z.val ⟨w,h'⟩,hz,map_one]
      rfl
    · change quadraticExponent R o (p.1.val / (ramifiedBase d h σ hσ P y).val) w = 0
      rw [quadratic_exponent_div,ramified_base_exponent,not_not.mp ((mem_ramified w).not.mp h'),
        Nat.cast_one,one_mul,he w hw h',sub_self]
  obtain ⟨x,hx⟩ := ramified_ray_preimage d h σ hσ P S hS z hz' hz
  refine ⟨x,(signed_norms_mem _ _ _ _).mpr ⟨y,1,?_⟩⟩
  rw [map_one,mul_one]
  refine Prod.ext ?_ ?_
  · change p.1 / ramifiedRay d h σ hσ P S hS x = _
    rw [hx]
    unfold z
    exact div_div_cancel _ _
  · change p.2 / 1 = _
    rw [div_one,hy]

end SelmerRank.HigherRecord

