import SelmerRank.HigherHilbertLocalCharacter
import SelmerRank.HigherHilbertRayCharacter

/-! A character on ray ideals is determined by the ordinary prime factors. -/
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

include hσ hS in
theorem prime_part_ray_factor (x : rayIdeals S) (v : FinitePrime K) :
    primePart d h σ hσ P v (Y x) =
      if v ∈ S then 1 else (primePart d h σ hσ P v (j (globalUniformizer v))) ^
        FractionalIdeal.count K v x.val.val := by
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv]
    apply Subtype.ext
    apply quadratic_divisor_ext R o
    · intro w
      change quadraticExponent R o (primePartValue d h σ P v (ramifiedRayValue d h σ P S hS x)) w =
        FractionalIdeal.count L w 1
      rw [prime_part_exponent,ramified_ray_exponent,FractionalIdeal.count_one]
      split
      · rename_i hw
        rw [hw,x.property v hv]
      · rfl
    · intro w
      change quadraticComponent R o w (primePartValue d h σ P v (ramifiedRayValue d h σ P S hS x)) =
        quadraticComponent R o w 1
      rw [prime_part_component,ramified_ray_component,map_one]
      simp
  rw [ite_eq_right hv]
  apply Subtype.ext
  apply quadratic_divisor_ext R o
  · intro w
    change quadraticExponent R o (primePartValue d h σ P v (ramifiedRayValue d h σ P S hS x)) w =
      quadraticExponent R o ((primePartValue d h σ P v (j (globalUniformizer v)).val) ^
        FractionalIdeal.count K v x.val.val) w
    rw [prime_part_exponent,ramified_ray_exponent]
    unfold quadraticExponent
    rw [map_zpow,Units.val_zpow_eq_zpow_val,FractionalIdeal.count_zpow,←quadraticExponent,
      prime_part_exponent,ramified_base_exponent d h σ hσ P (globalUniformizer v) w]
    by_cases hw : underPrime K w = v
    · have hn : w ∉ R := fun h' => hv (hw ▸ hS ⟨w,h'⟩)
      simp [hw,not_not.mp ((mem_ramified w).not.mp hn),globalUniformizer_order]
    · simp [hw]
  · intro w
    change quadraticComponent R o w (primePartValue d h σ P v (ramifiedRayValue d h σ P S hS x)) =
      quadraticComponent R o w ((primePartValue d h σ P v (j (globalUniformizer v)).val) ^
        FractionalIdeal.count K v x.val.val)
    have hn : underPrime K w.val ≠ v := fun he => hv (he ▸ hS w)
    rw [prime_part_component,ite_eq_right hn,map_zpow,prime_part_component,ite_eq_right hn,one_zpow]


include hσ hS in
theorem ray_character_nontrivial (x : rayIdeals S) (hx : χ (Y x,1) ≠ 1) :
    ∃ v ∉ S, finitePartCharacter d h σ hσ P χ v (globalUniformizer v) ≠ 1 := by
  let T := S ∪ (eventually_cofinite.mp (FractionalIdeal.finite_factors x.val.val)).toFinset
  have hT (w : FinitePrime L) (hw : quadraticExponent R o (Y x).val w ≠ 0) : underPrime K w ∈ T := by
    apply Finset.mem_union_right
    apply (Set.Finite.mem_toFinset _).mpr
    exact fun he => hw ((ramified_ray_exponent d h σ P S hS x w).trans he)
  have hR (w : ↥(ramified K (QuadraticField d h))) : underPrime K w.val ∈ T :=
    Finset.mem_union_left _ (hS w)
  by_contra! hn
  apply hx
  rw [←prime_part_prod d h σ hσ P (Y x) T hT hR]
  have he : ((∏ v ∈ T, primePart d h σ hσ P v (Y x)), (1 : quadraticSigns d h → Multiplicative (ZMod 2))) =
      ∏ v ∈ T, (primePart d h σ hσ P v (Y x),1) := by
    apply Prod.ext
    · rw [Prod.fst_prod]
    · rw [Prod.snd_prod]
      simp
  rw [he,map_prod]
  apply Finset.prod_eq_one
  intro v _
  rw [prime_part_ray_factor d h σ hσ P S hS x v]
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv]
    exact map_one χ
  · rw [ite_eq_right hv]
    let b := (primePart d h σ hσ P v (j (globalUniformizer v)),
      (1 : quadraticSigns d h → Multiplicative (ZMod 2)))
    have he : χ b = 1 := hn v hv
    have hu := map_zpow χ b (FractionalIdeal.count K v x.val.val)
    rw [he,one_zpow] at hu
    refine Eq.trans ?_ hu
    apply congrArg χ
    exact Prod.ext rfl (one_zpow _).symm

include hσ hχ in
theorem ray_character_witness (T : Finset (FinitePrime K)) :
    ∃ v ∉ T, finitePartCharacter d h σ hσ P χ v (globalUniformizer v) ≠ 1 := by
  let U := T ∪ (ramified K L).image (underPrime K)
  have hU (w : ↥(ramified K (QuadraticField d h))) : underPrime K w.val ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩)
  have hne : ∃ p, χ p ≠ 1 := by
    by_contra! he
    have ht : (J) = ⊤ := eq_top_iff.mpr fun p _ => (hχ _).mp (he p)
    have h₂ := ramified_index_lower d h σ hσ P
    rw [ht,Subgroup.index_top] at h₂
    omega
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,hx⟩ := ramified_ray_generate d h σ hσ P U hU
    (fun v => 3*localNatOrder v.val (2:LocalIntegers v.val)+1) (fun _ => le_rfl) p
  have he := (hχ _).mpr hx
  rw [map_div,div_eq_one] at he
  obtain ⟨v,hv,hv'⟩ := ray_character_nontrivial d h σ hσ P χ U hU x (he ▸ hp)
  exact ⟨v,fun h' => hv (Finset.mem_union_left _ h'),hv'⟩

end SelmerRank.HigherRecord

