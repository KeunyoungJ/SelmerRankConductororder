import SelmerRank.HigherHilbertQuotient

/-! The sign-adjusted norm index is at least two. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField Subgroup SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "N" => hilbertNorm d h σ
local notation "D" => hilbertDiff d h σ
local notation "t" => Finset.card (Finset.filter (InfinitePlace.IsUnramifiedIn L) (Finset.univ : Finset (InfinitePlace K)))ᶜ
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap K L))
variable {B H : Type} [CommGroup B] [CommGroup H] (f : (QuadraticField d h)ˣ →* B)
    (n δ : B →* B) (s : Kˣ →* H)

include hσ in
def quadraticFixedBase (hd : f.comp D = δ.comp f) : Kˣ →* δ.ker :=
  (f.comp ι).codRestrict δ.ker fun x =>
    fixed_map f D δ hd ⟨ι x,by rw [quadratic_units_fixed K d h σ hσ]; exact ⟨x,rfl⟩,rfl⟩

def quadraticFixedNorm (hn' : n.range ≤ δ.ker) : B →* δ.ker :=
  n.codRestrict δ.ker fun x => hn' ⟨x,rfl⟩

include hσ in
theorem quadratic_fixed_quotient (hd : f.comp D = δ.comp f) (hn' : n.range ≤ δ.ker) :
    ((quadraticFixedBase d h σ hσ f δ hd).range ⊔ (quadraticFixedNorm n δ hn').range).index =
      quotientIndex f D n δ := by
  have e : (quadraticFixedBase d h σ hσ f δ hd).range.map δ.ker.subtype = (D).ker.map f := by
    rw [MonoidHom.map_range,quadratic_units_fixed K d h σ hσ,MonoidHom.map_range]
    rfl
  have h' : (quadraticFixedNorm n δ hn').range.map δ.ker.subtype = n.range := by
    rw [MonoidHom.map_range]
    rfl
  rw [←relIndex_top_right,←relIndex_map_map_of_injective _ _ δ.ker.subtype_injective,Subgroup.map_sup,
    e,h',Subgroup.map_top,Subgroup.range_subtype]
  rfl

include hσ in
theorem quadratic_fixed_obstruction (hd : f.comp D = δ.comp f) (hn' : n.range ≤ δ.ker) :
    ((N).range.comap ι).relIndex ((quadraticFixedNorm n δ hn').range.comap
      (quadraticFixedBase d h σ hσ f δ hd)) = obstructionIndex f N D n := by
  rw [relIndex_comap,obstructionIndex]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨z,hz⟩,rfl⟩
    exact ⟨by rw [quadratic_units_fixed K d h σ hσ]; exact ⟨y,rfl⟩,z,congrArg Subtype.val hz⟩
  · rintro ⟨hy,z,hz⟩
    rw [quadratic_units_fixed K d h σ hσ] at hy
    obtain ⟨y,rfl⟩ := hy
    exact ⟨y,⟨z,Subtype.ext hz⟩,rfl⟩

variable [NumberField (QuadraticField d h)]

include hσ in
theorem quadratic_signed_lower [Finite H] (hi : f.range.index ≠ 0)
    (hU : f.ker ≤ (integralUnits L).range)
    (hj : f.ker.relIndex (integralUnits L).range ≠ 0)
    (hs : f.ker.map (Units.map σ.toRingEquiv.toMonoidHom) ≤ f.ker)
    (hn : f.comp N = n.comp f) (hd : f.comp D = δ.comp f)
    (hn' : n.range ≤ δ.ker) (hex' : n.ker = δ.range)
    (hsign : (N).range.comap ι ≤ s.ker) (hcard : Nat.card H = 2^t) :
    2 ≤ (signedNorms (quadraticFixedBase d h σ hσ f δ hd) (quadraticFixedNorm n δ hn') s).index := by
  obtain ⟨hQ,hC⟩ := quadratic_divisor_ratio d h σ hσ f n δ hi hU hj hs hn hd hn' hex'
  apply signed_norms_lower _ _ s _ hsign
  · rw [quadratic_fixed_obstruction d h σ hσ]
    exact hC
  · rw [hcard,quadratic_fixed_quotient d h σ hσ,quadratic_fixed_obstruction d h σ hσ]
    exact hQ
end SelmerRank.HigherRecord

