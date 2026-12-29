import SelmerRank.HigherHilbertRayUnit

/-! The ray ideal obtained by removing a fixed finite set of primes
from a principal divisor. -/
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
local notation "B" => quadraticDivisor R o

local notation "t" => ramifiedAction d h σ hσ P
local notation "N" => quadraticProduct t
local notation "D" => quadraticDifference t

local notation "j" => ramifiedBase d h σ hσ P
local notation "J" => ramifiedNorms d h σ hσ P

variable (χ : ((quadraticDifference (ramifiedAction d h σ hσ P)).ker ×
      (quadraticSigns d h → Multiplicative (ZMod 2))) →* Multiplicative (ZMod 2))
    (hχ : ∀ x, χ x = 1 ↔ x ∈ ramifiedNorms d h σ hσ P)


variable (S : Finset (FinitePrime K)) (hS : ∀ w : ↥(ramified K (QuadraticField d h)), underPrime K w.val ∈ S)
local notation "Y" => ramifiedRay d h σ hσ P S hS
local notation "Y'" => ramifiedSignedRay d h σ hσ P S hS

theorem ray_of_element (a : Kˣ) :
    ∃ x : rayIdeals S, ∀ v, FractionalIdeal.count K v x.val.val =
      if v ∈ S then 0 else ordPrime K v a := by
  let g := fun v => if v ∈ S then 0 else ordPrime K v a
  have hg : ∀ᶠ v in cofinite, g v = 0 := (ordPrime_cofinite a).mono fun v hv => by simp [g,hv]
  let I := Units.mk0 (∏ᶠ v : FinitePrime K, (v.asIdeal : NFFractionalIdeal K)^g v)
    (finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))
  have hI : ∀ v, FractionalIdeal.count K v I.val = g v := fun v => FractionalIdeal.count_finprod K v g hg
  exact ⟨⟨I,fun v hv => (hI v).trans (ite_eq_left hv)⟩,hI⟩

include hσ hS in
theorem ray_part_principal (a : Kˣ) (x : rayIdeals S)
    (hx : ∀ v, FractionalIdeal.count K v x.val.val = if v ∈ S then 0 else ordPrime K v a) :
    Y x * ∏ v ∈ S, primePart d h σ hσ P v (j a) = j a := by
  apply Subtype.ext
  apply quadratic_divisor_ext R o
  · intro w
    change quadraticExponent R o ((ramifiedRayValue d h σ P S hS x) *
      (D).ker.subtype (∏ v ∈ S, primePart d h σ hσ P v (j a))) w = _
    rw [quadratic_exponent_mul,ramified_ray_exponent,hx]
    unfold quadraticExponent
    rw [map_prod,map_prod]
    let g := fun v => quadraticForget R o ((D).ker.subtype (primePart d h σ hσ P v (j a)))
    have he : ∀ v ∈ S, (Units.coeHom _) (g v) ≠ 0 := fun _ _ => Units.ne_zero _
    change _ + FractionalIdeal.count L w ((Units.coeHom _) (∏ v ∈ S,g v)) = _
    rw [map_prod,FractionalIdeal.count_prod L w S _ he]
    change _ + ∑ v ∈ S, quadraticExponent R o (primePartValue d h σ P v (j a).val) w =
      quadraticExponent R o (j a).val w
    by_cases hv : underPrime K w ∈ S
    · rw [ite_eq_left hv,zero_add,Finset.sum_eq_single_of_mem _ hv]
      · rw [prime_part_exponent,ite_eq_left rfl]
      · intro v _ he'
        rw [prime_part_exponent,ite_eq_right (Ne.symm he')]
    · have hn : w ∉ R := fun h' => hv (hS ⟨w,h'⟩)
      rw [ite_eq_right hv,ramified_base_exponent d h σ hσ P a w,
        not_not.mp ((mem_ramified w).not.mp hn),Nat.cast_one,one_mul]
      rw [Finset.sum_eq_zero,add_zero]
      intro v hv'
      rw [prime_part_exponent,ite_eq_right (fun (he' : underPrime K w = v) => hv (he'.symm ▸ hv'))]
  · intro w
    change quadraticComponent R o w (ramifiedRayValue d h σ P S hS x *
      (D).ker.subtype (∏ v ∈ S, primePart d h σ hσ P v (j a))) = _
    rw [map_mul,ramified_ray_component,one_mul,map_prod,map_prod,Finset.prod_eq_single_of_mem _ (hS w)]
    · change quadraticComponent R o w (primePartValue d h σ P _ _) = _
      rw [prime_part_component,ite_eq_left rfl]
    · intro v _ hv
      change quadraticComponent R o w (primePartValue d h σ P v _) = _
      rw [prime_part_component,ite_eq_right (Ne.symm hv)]


include hσ hS hχ in
theorem ray_part_relation (a : Kˣ) (x : rayIdeals S)
    (hx : ∀ v, FractionalIdeal.count K v x.val.val = if v ∈ S then 0 else ordPrime K v a) :
    χ (Y' x) * (∏ v ∈ S, finitePartCharacter d h σ hσ P χ v a) *
      (∏ w, archPartCharacter d h σ hσ P χ w a) = 1 := by
  have hc : χ (j a,quadraticSign d h a) = 1 :=
    (hχ _).mpr ((signed_norms_mem _ _ _ _).mpr ⟨a,1,by rw [map_one,mul_one]⟩)
  rw [arch_part_prod]
  change χ (Y x,1) * (∏ v ∈ S, χ (primePart d h σ hσ P v (j a),1)) * _ = 1
  rw [←map_prod,←map_mul,←map_mul,←hc]
  apply congrArg χ
  apply Prod.ext
  · rw [Prod.fst_mul,Prod.fst_mul,Prod.fst_prod,mul_one]
    exact ray_part_principal d h σ hσ P S hS a x hx
  · rw [Prod.snd_mul,Prod.snd_mul,Prod.snd_prod]
    simp

end SelmerRank.HigherRecord

