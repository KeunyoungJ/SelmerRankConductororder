import SelmerRank.HigherHilbertCharacterClose

/-! A common signed ray label determines all local character restrictions. -/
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
    (m : S → ℕ) (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)
local notation "G" => Multiplicative (ZMod 2)
local notation "Y" => ramifiedSignedRay d h σ hσ P S hS

structure RayComparison {E : Type} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (l : FinitePrime K → Kˣ →* G) (b : InfinitePlace K → Kˣ →* G)
    (g : SignedRay S (rayModulus S m) →* G) : Prop where
  label : QuadraticEuler.QuadraticLabel S E (g ∘ signedLabel S (rayModulus S m))
  principal : ∀ a : Kˣ, ∀ x : rayIdeals S,
    (∀ v, FractionalIdeal.count K v x.val.val = if v ∈ S then 0 else ordPrime K v a) →
      g (QuotientGroup.mk x) * (∏ v ∈ S, l v a) * (∏ w, b w a) = 1
  finite : ∀ (v : S) (a y : Kˣ),
    (∀ u : S, localValuation u.val ((finiteUnitsMap u.val y).val /
      (if u.val = v.val then finiteUnitsMap u.val a else 1).val - 1) ≤ residueThreshold (m u)) →
    (∀ w : RealPlaces K, ¬ w.val.embedding_of_isReal w.property y.val < 0) →
      (∏ u ∈ S, l u y) * (∏ w, b w y) = l v.val a
  arch : ∀ (w : InfinitePlace K) (a y : Kˣ),
    (∀ u : S, localValuation u.val ((finiteUnitsMap u.val y).val-1) ≤ residueThreshold (m u)) →
    (∀ v : RealPlaces K, v.val.embedding_of_isReal v.property y.val < 0 ↔
      v.val = w ∧ v.val.embedding_of_isReal v.property a.val < 0) →
      (∏ u ∈ S, l u y) * (∏ v, b v y) = b w a

include hσ hS hχ hm in
theorem ray_comparison (hBW : BarroeroWidmerInput) :
    ∃ g : SignedRay S (rayModulus S m) →* G,
      RayComparison (E:=L) S m (finitePartCharacter d h σ hσ P χ)
        (archPartCharacter d h σ hσ P χ) g := by
  let g := QuotientGroup.lift (rayPrincipal S (rayModulus S m)) (χ.comp Y)
    (fun x hx => (hχ _).mpr (ramified_ray_principal d h σ hσ P S hS m hm hx))
  have hne : ∃ p, χ p ≠ 1 := by
    by_contra! he
    have ht : (J) = ⊤ := eq_top_iff.mpr fun p _ => (hχ _).mp (he p)
    have h₂ := ramified_index_lower d h σ hσ P
    rw [ht,Subgroup.index_top] at h₂
    omega
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,hx⟩ := ramified_ray_generate d h σ hσ P S hS m hm p
  have he := (hχ _).mpr hx
  rw [map_div,div_eq_one] at he
  have hs : Function.Surjective g :=
    QuadraticEuler.binary_surjective (by rw [Fintype.card_multiplicative,ZMod.card]) g
      (a:=QuotientGroup.mk x) (show χ (Y x) ≠ 1 from he ▸ hp)
  refine ⟨g,ramified_character_label d h σ hσ P S hS m hm hBW χ hχ g (fun _ => rfl) hs,
    fun a x hx => ray_part_relation d h σ hσ P χ hχ S hS a x hx,
    finite_part_single d h σ hσ P χ hχ S m hm,arch_part_single d h σ hσ P χ hχ S m hm⟩

end SelmerRank.HigherRecord

