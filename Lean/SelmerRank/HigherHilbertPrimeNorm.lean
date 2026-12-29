import SelmerRank.HigherHilbertPrimePart
import SelmerRank.HigherHilbertInert
import SelmerRank.HigherHilbertRaySplit

/-! The norm test for the part of a principal divisor above one prime. -/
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

local notation "j" => ramifiedBase d h σ hσ P
local notation "F" => ramifiedNorm d h σ hσ P

include hσ in
theorem prime_part_ramified_norm (w : ↥(ramified K (QuadraticField d h))) (a : Kˣ)
    (ha : finiteHilbertBit (underPrime K w.val) d a = 0) :
    primePart d h σ hσ P (underPrime K w.val) (j a) ∈ (F).range := by
  rw [finiteHilbertBit,normBit_eq_zero,←(P w).norm] at ha
  obtain ⟨b,hb⟩ := ha
  have hb₀ : quadraticComponent R o w (j a).val = b * (P w).action b :=
    (ramified_base_component d h σ hσ P a w).trans hb.symm
  let c := Pi.mulSingle (M:=fun u => (P u).group) w b
  let g := fun u : FinitePrime L => if u = w.val then ((P w).order b).toAdd else 0
  have hg : ∀ᶠ u in cofinite, g u = 0 := by
    filter_upwards [eventually_cofinite_ne w.val] with u hu
    exact ite_eq_right hu
  have hc (u : ↥(ramified K (QuadraticField d h))) : g u.val = ((P u).order (c u)).toAdd := by
    by_cases hu : u = w
    · subst u
      simp [c,g]
    · have hu' : u.val ≠ w.val := fun he => hu (Subtype.ext he)
      simp [c,g,hu,hu']
  let y := quadraticAssemble R o g hg c hc
  refine ⟨y,Subtype.ext ?_⟩
  change y * t y = primePartValue d h σ P (underPrime K w.val) (j a).val
  apply quadratic_divisor_ext R o
  · intro u
    rw [quadratic_exponent_mul,prime_part_exponent]
    unfold ramifiedAction
    rw [quadratic_exponent_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
    unfold y
    rw [quadratic_exponent_assemble,quadratic_exponent_assemble]
    by_cases he : underPrime K u = underPrime K w.val
    · rcases quadratic_prime_orbit d h σ hσ w.val u he with h'|h'
      all_goals
        rw [h']
        try rw [quadratic_ramified_fixed d h σ w]
        rw [ite_eq_left rfl,quadratic_exponent_component R o _ w]
        try rw [quadratic_ramified_fixed d h σ w]
      all_goals
        refine Eq.trans ?_ (congrArg (fun z => ((P w).order z).toAdd) hb₀.symm)
        rw [map_mul,←MonoidHom.comp_apply (P w).order (P w).action,(P w).order_fixed]
        simp [g]
    · have hu : u ≠ w.val := fun h' => he (h' ▸ rfl)
      have hu' : τ u ≠ w.val := fun h' => he (by rw [←transported_under σ u,h'])
      simp [g,hu,hu',he]
  · intro u
    rw [map_mul,prime_part_component]
    unfold ramifiedAction
    rw [quadratic_component_action R o τ (quadratic_prime_twice d h σ hσ)
      (quadratic_ramified_fixed d h σ) s (fun w => (P w).order_fixed)]
    unfold y
    rw [quadratic_component_assemble]
    by_cases he : underPrime K u.val = underPrime K w.val
    · obtain rfl := ramified_target_unique d h σ hσ u w he
      rw [ite_eq_left rfl]
      exact (by simp [c] : c u * (P u).action (c u) = b * (P u).action b).trans hb₀.symm
    · have hu : u ≠ w := fun h' => he (h' ▸ rfl)
      simp [c,he,hu]


variable (S : Finset (FinitePrime K)) (hS : ∀ w : ↥(ramified K (QuadraticField d h)), underPrime K w.val ∈ S)
open CubicRayClass

include hσ hS in
theorem prime_part_ray (v : FinitePrime K) (hv : v ∉ S) (ha : Away S (prime v))
    (a : Kˣ) :
    primePart d h σ hσ P v (j a) =
      (ramifiedRay d h σ hσ P S hS (rayIntegral S (prime v) ha)) ^ (ordPrime K v a) := by
  apply Subtype.ext
  apply quadratic_divisor_ext R o
  · intro w
    change quadraticExponent R o (primePartValue d h σ P v (j a).val) w =
      quadraticExponent R o ((ramifiedRayValue d h σ P S hS (rayIntegral S (prime v) ha)) ^
        (ordPrime K v a)) w
    rw [prime_part_exponent]
    have he := ramified_base_exponent d h σ hσ P a w
    rw [he]
    unfold quadraticExponent
    rw [map_zpow,Units.val_zpow_eq_zpow_val,FractionalIdeal.count_zpow]
    rw [←quadraticExponent,ramified_ray_exponent]
    change _ = ordPrime K v a * FractionalIdeal.count K (underPrime K w) (v.asIdeal : NFFractionalIdeal K)
    rw [FractionalIdeal.count_maximal]
    by_cases he : underPrime K w = v
    · have hn : w ∉ R := fun h' => hv (he ▸ hS ⟨w,h'⟩)
      simp [he,not_not.mp ((mem_ramified w).not.mp hn)]
    · simp [he,Ne.symm he]
  · intro w
    change quadraticComponent R o w (primePartValue d h σ P v (j a).val) =
      quadraticComponent R o w ((ramifiedRayValue d h σ P S hS (rayIntegral S (prime v) ha)) ^
        (ordPrime K v a))
    have hn : underPrime K w.val ≠ v := fun he => hv (he ▸ hS w)
    rw [prime_part_component,ite_eq_right hn,map_zpow,ramified_ray_component,one_zpow]


include hσ in
theorem prime_part_norm (v : FinitePrime K) (a : Kˣ)
    (ha : finiteHilbertBit v d a = 0) :
    primePart d h σ hσ P v (j a) ∈ (F).range := by
  let T := (R).image (underPrime K)
  have hT (w : ↥(ramified K (QuadraticField d h))) : underPrime K w.val ∈ T :=
    Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩
  by_cases hv : v ∈ T
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact prime_part_ramified_norm d h σ hσ P ⟨w,hw⟩ a ha
  have hp : Away T (prime v) := by simpa using (away_prime_mul hv 1).mpr (away_one T)
  rw [prime_part_ray d h σ hσ P T hT v hv hp]
  rw [unramified_bit d h σ hσ v (fun w hw => not_not.mp ((mem_ramified w).not.mp
    fun h' => hv (hw ▸ hT ⟨w,h'⟩)))] at ha
  by_cases hs : (primesAbove (K:=L) v).card = 2
  · exact (F).range.zpow_mem (prime_part_split_norm d h σ hσ P T hT v hv hs hp) _
  · rw [ite_eq_right hs,ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
    norm_num at ha
    obtain ⟨n,hn⟩ := ha
    rw [hn,zpow_mul,zpow_ofNat]
    exact (F).range.zpow_mem (ramified_square_norm d h σ hσ P _) _

end SelmerRank.HigherRecord

