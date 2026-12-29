import SelmerRank.HigherRamifiedCoordinates
import SelmerRank.HigherReductionIntegral

/-! The residue extension is trivial, and the two conjugates have the
same reduction. The construction uses only a valuation ring above the
specified local ring, not uniqueness of its extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (d : Kˣ)
    (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
local notation "F₀" => LocalField v
local notation "L" => OddQuadraticField v d hodd
local notation "i" => algebraMap F₀ L
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
variable (B : ValuationSubring (OddQuadraticField v d hodd))
    (hB : B.comap (algebraMap (LocalField v) (OddQuadraticField v d hodd)) = LocalIntegers v)

def oddIntegralMap : A →+* B :=
  ((i).comp (A).subtype).codRestrict B.toSubring (fun a =>
    show (a:F₀) ∈ B.comap i from by rw [hB]; exact a.property)

theorem odd_integral_local : IsLocalHom (oddIntegralMap v d hodd B hB) := by
  constructor
  intro a ha
  have h := (B.valuation_eq_one_iff _).mp ha
  have h₁ : i (a:F₀)⁻¹ ∈ B := by
    rw [map_inv₀,←B.valuation_le_one_iff,map_inv₀]
    rw [show B.valuation (i (a:F₀)) = 1 from h,inv_one]
  have h₂ : (a:F₀)⁻¹ ∈ A := (congrArg (fun T : ValuationSubring F₀ => (a:F₀)⁻¹ ∈ T) hB).mp h₁
  have h₀ : (a:F₀) ≠ 0 := by
    intro e
    change B.valuation (i (a:F₀)) = 1 at h
    rw [e,map_zero,map_zero] at h
    exact zero_ne_one h
  let b : A := ⟨_,h₂⟩
  have hb : a*b = 1 := Subtype.ext (mul_inv_cancel₀ h₀)
  exact ⟨⟨a,b,hb,(mul_comm b a).trans hb⟩,rfl⟩

def oddResidueMap : k →+* IsLocalRing.ResidueField B :=
  letI := odd_integral_local v d hodd B hB
  IsLocalRing.ResidueField.map (oddIntegralMap v d hodd B hB)

theorem odd_residue_surjective : Function.Surjective (oddResidueMap v d hodd B hB) := by
  intro x
  obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective (R:=B) x
  obtain ⟨σ,hσ⟩ : ∃ σ : L ≃ₐ[F₀] L, σ ≠ 1 := by
    by_contra! h
    let : Unique (L ≃ₐ[F₀] L) := ⟨⟨1⟩,h⟩
    have ht := IsGalois.card_aut_eq_finrank (F:=LocalField v) (E:=OddQuadraticField v d hodd)
    rw [oddQuadraticField_finrank,Nat.card_unique] at ht
    omega
  obtain ⟨a,ha,_,he,_⟩ := odd_residue_coordinates v d hodd B hB σ hσ z z.property
  exact ⟨IsLocalRing.residue A a,he.symm⟩

include hB in
theorem odd_conjugate_integral (σ : L ≃ₐ[F₀] L) (x : L) :
    σ x ∈ B ↔ x ∈ B := by
  by_cases hs : σ = 1
  · rw [hs]; rfl
  constructor
  · intro hx
    obtain ⟨_,_,h,_⟩ := odd_residue_coordinates v d hodd B hB σ hs (σ x) hx
    rwa [(odd_conjugation v d hodd σ hs).2] at h
  · intro hx
    exact (odd_residue_coordinates v d hodd B hB σ hs x hx).choose_spec.choose_spec.choose

include hB in
theorem odd_conjugate_residue (σ : L ≃ₐ[F₀] L) (x : L) (hx : x ∈ B) (hy : σ x ∈ B) :
    IsLocalRing.residue B ⟨σ x,hy⟩ = IsLocalRing.residue B ⟨x,hx⟩ := by
  by_cases hs : σ = 1
  · subst σ; rfl
  obtain ⟨_,_,_,he,hf⟩ := odd_residue_coordinates v d hodd B hB σ hs x hx
  exact hf.trans he.symm

end SelmerRank.HigherRecord
