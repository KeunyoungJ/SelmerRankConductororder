import SelmerRank.HigherHilbertCharacterTriple

/-! Simultaneous local characters for an integral nonsquare parameter. -/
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


local notation "G" => Multiplicative (ZMod 2)
structure QuadraticCharacters (l : FinitePrime K → Kˣ →* G) (b : InfinitePlace K → Kˣ →* G) : Prop where
  finite_zero : ∀ v a, finiteHilbertBit v d a = 0 → l v a = 1
  arch_zero : ∀ w a, archHilbertBit w d a = 0 → b w a = 1
  relation : ∀ a, (∑ᶠ v, (l v a).toAdd) + ∑ w, (b w a).toAdd = 0
  witness : ∀ T : Finset (FinitePrime K), ∃ v ∉ T, l v (globalUniformizer v) ≠ 1
  comparisons : ∀ (S : Finset (FinitePrime K)) (m : S → ℕ),
    (∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v) →
    (∀ w : ↥(ramified K (QuadraticField d h)), underPrime K w.val ∈ S) →
    ∃ g : SignedRay S (rayModulus S m) →* G, RayComparison (E:=L) S m l b g

include hσ in
theorem quadratic_characters (hBW : BarroeroWidmerInput)
    (hd : ∀ v : FinitePrime K, localValuation v (finiteUnitsMap v d).val ≤ 1) :
    ∃ l b, QuadraticCharacters d h l b := by
  let P := fun w : ↥(ramified K (QuadraticField d h)) =>
    Classical.choice (quadratic_place_exists d h σ hσ w (hd _))
  let A := ramifiedNorms d h σ hσ P
  let S := (ramified K L).image (underPrime K)
  have hS (w : ↥(ramified K (QuadraticField d h))) : underPrime K w.val ∈ S :=
    Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩
  obtain ⟨χ,hχ⟩ := binary_character A (ramified_index d h σ hσ P S hS
    (fun v => 3*localNatOrder v.val (2:LocalIntegers v.val)+1) (fun _ => le_rfl) hBW)
  refine ⟨finitePartCharacter d h σ hσ P χ,archPartCharacter d h σ hσ P χ,?_,?_,?_,?_,?_⟩
  · exact finite_part_zero d h σ hσ P χ hχ
  · exact arch_part_zero d h σ hσ P χ
  · exact local_character_relation d h σ hσ P χ hχ
  · exact ray_character_witness d h σ hσ P χ hχ
  · exact fun T m hm hT => ray_comparison d h σ hσ P χ hχ T hT m hm hBW

end SelmerRank.HigherRecord

