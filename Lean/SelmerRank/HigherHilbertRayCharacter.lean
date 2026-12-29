import SelmerRank.HigherHilbertRaySplit
import SelmerRank.HigherFourRay

/-! The nontrivial signed norm character and its ray realization. -/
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


variable (m : S → ℕ) (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)

theorem binary_character {G : Type} [CommGroup G] (H : Subgroup G) (hH : H.index = 2) :
    ∃ χ : G →* Multiplicative (ZMod 2), ∀ x, χ x = 1 ↔ x ∈ H := by
  let b := fun x : G => if x ∈ H then (0:ZMod 2) else 1
  have hm (x y : G) : b (x*y) = b x + b y := by
    unfold b
    rw [Subgroup.mul_mem_iff_of_index_two hH]
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [hx,hy]
    decide
  refine ⟨⟨⟨fun x => Multiplicative.ofAdd (b x),by simp [b]⟩,
    fun x y => congrArg Multiplicative.ofAdd (hm x y)⟩,fun x => ?_⟩
  change Multiplicative.ofAdd (b x) = 1 ↔ _
  simp [b]

local notation "J" => ramifiedNorms d h σ hσ P
local notation "Y" => ramifiedSignedRay d h σ hσ P S hS

include hσ hS hm in
theorem ramified_character (hBW : BarroeroWidmerInput) :
    ∃ χ : ((D).ker × (quadraticSigns d h → Multiplicative (ZMod 2))) →* Multiplicative (ZMod 2),
      (∀ x, χ x = 1 ↔ x ∈ J) ∧
      ∃ g : SignedRay S (rayModulus S m) →* Multiplicative (ZMod 2),
        (∀ x : rayIdeals S, g (QuotientGroup.mk x) = χ (Y x)) ∧ Function.Surjective g := by
  obtain ⟨χ,hχ⟩ := binary_character J (ramified_index d h σ hσ P S hS m hm hBW)
  let g := QuotientGroup.lift (rayPrincipal S (rayModulus S m)) (χ.comp Y)
    (fun x hx => (hχ _).mpr (ramified_ray_principal d h σ hσ P S hS m hm hx))
  refine ⟨χ,hχ,g,fun _ => rfl,?_⟩
  have hne : ∃ x, χ x ≠ 1 := by
    by_contra! he
    have ht : (J) = ⊤ := eq_top_iff.mpr fun x _ => (hχ _).mp (he x)
    have h₂ := ramified_index_lower d h σ hσ P
    rw [ht,Subgroup.index_top] at h₂
    omega
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,hx⟩ := ramified_ray_generate d h σ hσ P S hS m hm p
  have he := (hχ _).mpr hx
  rw [map_div,div_eq_one] at he
  intro z
  rcases (show z = 1 ∨ z = χ p by
    have h := (show ∀ a b : Multiplicative (ZMod 2), b ≠ 1 → a = 1 ∨ a = b by decide)
    exact h _ _ hp) with rfl|rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨QuotientGroup.mk x,he.symm⟩


include hσ hS hm in
theorem ramified_character_label (hBW : BarroeroWidmerInput)
    (χ : ((D).ker × (quadraticSigns d h → Multiplicative (ZMod 2))) →* Multiplicative (ZMod 2))
    (hχ : ∀ x, χ x = 1 ↔ x ∈ J)
    (g : SignedRay S (rayModulus S m) →* Multiplicative (ZMod 2))
    (hg : ∀ x : rayIdeals S, g (QuotientGroup.mk x) = χ (Y x)) (hs : Function.Surjective g) :
    QuadraticEuler.QuadraticLabel S L (g ∘ signedLabel S (rayModulus S m)) := by
  refine ⟨QuadraticEuler.signed_ray_label S m hBW (fun v => by specialize hm v; omega) g hs,
    quadraticField_finrank d h,fun w hw => not_not.mp ((mem_ramified w).not.mp
      fun h' => hw (hS ⟨w,h'⟩)),fun v hv ht => ?_⟩
  have ha : Away S (prime v) := by simpa using (away_prime_mul hv 1).mpr (away_one S)
  rw [Function.comp_apply,signed_label_eq S _ _ ha]
  rw [show g (QuotientGroup.mk' _ (rayIntegral S (prime v) ha)) = χ (Y (rayIntegral S (prime v) ha)) from hg _]
  exact (hχ _).mpr (ramified_split_norm d h σ hσ P S hS v hv ht ha)

end SelmerRank.HigherRecord

