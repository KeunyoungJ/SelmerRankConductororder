import SelmerRank.HigherHilbertPrimeNorm

/-! A signed norm character restricts to each finite or real place. -/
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

include d h σ hσ P χ in
def finitePartCharacter (v : FinitePrime K) : Kˣ →* Multiplicative (ZMod 2) :=
  χ.comp (((primePart d h σ hσ P v).comp j).prod 1)

include d h σ hσ P χ in
def archPartCharacter (w : InfinitePlace K) : Kˣ →* Multiplicative (ZMod 2) :=
  if e : w ∈ quadraticSigns d h then
    χ.comp ((1 : Kˣ →* (D).ker).prod
      ((MonoidHom.mulSingle (fun _ => Multiplicative (ZMod 2)) ⟨w,e⟩).comp
        ((Pi.evalMonoidHom (fun _ => Multiplicative (ZMod 2)) ⟨w,e⟩).comp (quadraticSign d h))))
  else 1

include hσ hχ in
theorem finite_part_zero (v : FinitePrime K) (a : Kˣ) (ha : finiteHilbertBit v d a = 0) :
    finitePartCharacter d h σ hσ P χ v a = 1 := by
  obtain ⟨y,hy⟩ := prime_part_norm d h σ hσ P v a ha
  refine (hχ _).mpr ((signed_norms_mem _ _ _ _).mpr ⟨1,y,?_⟩)
  rw [map_one,one_mul,map_one]
  exact Prod.ext hy.symm rfl

include hσ in
theorem arch_part_zero (w : InfinitePlace K) (a : Kˣ) (ha : archHilbertBit w d a = 0) :
    archPartCharacter d h σ hσ P χ w a = 1 := by
  unfold archPartCharacter
  split
  · change χ (1,Pi.mulSingle _ (Multiplicative.ofAdd (archHilbertBit w d a))) = _
    rw [ha]
    rw [show Multiplicative.ofAdd (0:ZMod 2) = 1 from rfl,Pi.mulSingle_one]
    exact map_one χ
  · rfl


theorem binary_restriction {G : Type} [CommGroup G] (u : G →* Multiplicative (ZMod 2))
    (b : G → ZMod 2) (hb : ∀ x y, b (x*y) = b x + b y)
    (hu : ∀ x, b x = 0 → u x = 1) :
    (∀ x, u x = 1) ∨ ∀ x, (u x).toAdd = b x := by
  by_cases ht : ∀ x, u x = 1
  · exact Or.inl ht
  obtain ⟨x,hx⟩ := not_forall.mp ht
  have hn : b x ≠ 0 := fun he => hx (hu x he)
  have he : b x = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hn
  right
  intro y
  by_cases hy : b y = 0
  · rw [hu y hy,hy]
    rfl
  have hy' := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hy
  have hp := hu (x*y) (by rw [hb,he,hy']; decide)
  rw [map_mul] at hp
  rw [hy']
  exact (show ∀ p q : Multiplicative (ZMod 2), p ≠ 1 → p * q = 1 → q.toAdd = 1 by decide)
    _ _ hx hp

include hσ hχ in
theorem finite_part_choice (v : FinitePrime K) :
    (∀ a, finitePartCharacter d h σ hσ P χ v a = 1) ∨
    ∀ a, (finitePartCharacter d h σ hσ P χ v a).toAdd = finiteHilbertBit v d a :=
  binary_restriction _ (finiteHilbertBit v d) (hilbert_finite_mul v d)
    (finite_part_zero d h σ hσ P χ hχ v)

include hσ in
theorem arch_part_choice (w : InfinitePlace K) :
    (∀ a, archPartCharacter d h σ hσ P χ w a = 1) ∨
    ∀ a, (archPartCharacter d h σ hσ P χ w a).toAdd = archHilbertBit w d a :=
  binary_restriction _ (archHilbertBit w d) (hilbert_infinite_mul w d)
    (arch_part_zero d h σ hσ P χ w)


include hσ in
theorem arch_part_prod (a : Kˣ) :
    ∏ w, archPartCharacter d h σ hσ P χ w a = χ (1,quadraticSign d h a) := by
  rw [←Finset.prod_subset (f:=fun w => archPartCharacter d h σ hσ P χ w a)
    (quadraticSigns d h).subset_univ
    (fun w _ hw => by rw [archPartCharacter,dite_eq_right hw]; rfl),←Finset.prod_coe_sort]
  let z := quadraticSign d h a
  have he : ∀ w : ↥(quadraticSigns d h), archPartCharacter d h σ hσ P χ w.val a =
      χ (1,Pi.mulSingle w (z w)) := by
    intro w
    unfold archPartCharacter
    rw [dite_eq_left w.property]
    rfl
  simp_rw [he,←map_prod]
  refine congrArg χ (Prod.ext ?_ ?_)
  · rw [Prod.fst_prod]
    simp
  · rw [Prod.snd_prod]
    exact Finset.univ_prod_mulSingle z

include hσ hχ in
theorem local_character_relation (a : Kˣ) :
    (∑ᶠ v, (finitePartCharacter d h σ hσ P χ v a).toAdd) +
      ∑ w, (archPartCharacter d h σ hσ P χ w a).toAdd = 0 := by
  let Z := (ramifiedBase d h σ hσ P a)
  let T := (ramified K L).image (underPrime K) ∪ (hilbert_finite_support d a).toFinset ∪
    (eventually_cofinite.mp (ordPrime_cofinite a)).toFinset
  have hT (w : FinitePrime L) (hw : quadraticExponent R o Z.val w ≠ 0) : underPrime K w ∈ T := by
    rw [ramified_base_exponent d h σ hσ P a w] at hw
    apply Finset.mem_union_right
    exact (Set.Finite.mem_toFinset _).mpr (fun he => hw (by rw [he,mul_zero]))
  have hR (w : ↥(ramified K (QuadraticField d h))) : underPrime K w.val ∈ T :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩))
  have hs : Function.support (fun v => (finitePartCharacter d h σ hσ P χ v a).toAdd) ⊆ T := by
    intro v hv
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ?_))
    exact fun he => hv (congrArg Multiplicative.toAdd (finite_part_zero d h σ hσ P χ hχ v a he))
  rw [finsum_eq_sum_of_support_subset _ hs]
  have hf : (∏ v ∈ T, finitePartCharacter d h σ hσ P χ v a) = χ (Z,1) := by
    change ∏ v ∈ T, χ (primePart d h σ hσ P v Z,1) = _
    rw [←map_prod]
    apply congrArg χ
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_prod]
      exact prime_part_prod d h σ hσ P Z T hT hR
    · rw [Prod.snd_prod]
      simp
  have h₁ : χ (Z,quadraticSign d h a) = 1 :=
    (hχ _).mpr ((signed_norms_mem _ _ _ _).mpr ⟨a,1,by rw [map_one,mul_one]⟩)
  have h₂ : (∏ v ∈ T, finitePartCharacter d h σ hσ P χ v a) *
      (∏ w, archPartCharacter d h σ hσ P χ w a) = 1 := by
    rw [hf,arch_part_prod,←map_mul]
    simpa using h₁
  simpa using congrArg Multiplicative.toAdd h₂

end SelmerRank.HigherRecord

