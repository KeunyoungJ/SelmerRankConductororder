import SelmerRank.HigherKramerUnramified

/-! Quadratic conjugation descends to the nontrivial residue automorphism. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v
local instance kramerConjChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
variable (B : ValuationSubring (QuadraticField d h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField d h)) = LocalIntegers v)

variable (a : LocalIntegers v) (ha : (a:LocalField v) = d.val) (hn : ¬ IsSquare (IsLocalRing.residue (LocalIntegers v) a))
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
local notation "T" => IsLocalRing.ResidueField B
local notation "g" => kramerResidueMap v d h B hB

include hB ha hn in
theorem kramer_conjugate_integral (x : L) : σ x ∈ B ↔ x ∈ B := by
  by_cases hs : σ = 1
  · rw [hs]; rfl
  have he (y : L) (hy : y ∈ B) : σ y ∈ B := by
    obtain ⟨c,b,hc,hb⟩ := hilbert_coordinates d h σ hs y
    obtain ⟨hc',hb'⟩ := kramer_basis_integral v d h B hB a ha hn c b (hc ▸ hy)
    rw [hb]
    apply B.sub_mem
    · exact (kramerIntegralMap v d h B hB ⟨c,hc'⟩).property
    · exact mul_mem (kramerIntegralMap v d h B hB ⟨b,hb'⟩).property
        (kramer_root_integral v d h B hB a ha)
  exact ⟨fun h' => (hilbert_involutive d h σ hs x) ▸ he _ h',he _⟩

def kramerConjugation (ht : ∀ x : L, σ x ∈ B ↔ x ∈ B) : B ≃+* B :=
  RingEquiv.ofBijective (RingHom.codRestrict (σ.toRingHom.comp B.subtype) B.toSubring
    (fun x => (ht _).mpr x.property)) (by
      constructor
      · exact fun _ _ h' => Subtype.ext (σ.injective (congrArg Subtype.val h'))
      · intro x
        exact ⟨⟨σ.symm x.val,(ht _).mp (by rw [σ.apply_symm_apply]; exact x.property)⟩,
          Subtype.ext (σ.apply_symm_apply _)⟩)

def kramerResidueAut (ht : ∀ x : L, σ x ∈ B ↔ x ∈ B) :
    letI := (g).toAlgebra
    T ≃ₐ[k] T :=
  letI := (g).toAlgebra
  { IsLocalRing.ResidueField.mapEquiv (kramerConjugation v d h B σ ht) with
    commutes' := by
      intro y
      obtain ⟨b,rfl⟩ := IsLocalRing.residue_surjective (R:=A) y
      change IsLocalRing.residue B _ = IsLocalRing.residue B (kramerIntegralMap v d h B hB b)
      exact congrArg _ (Subtype.ext (σ.commutes (b:F))) }

include hB ha hn hσ in
theorem kramer_conjugate_residue (h₂' : (2:k) ≠ 0) :
    letI := (g).toAlgebra
    ∃ τ : T ≃ₐ[k] T, τ ≠ 1 ∧
      ∀ (x : L) (hx : x ∈ B) (hy : σ x ∈ B),
        τ (IsLocalRing.residue B ⟨x,hx⟩) = IsLocalRing.residue B ⟨σ x,hy⟩ := by
  let := (g).toAlgebra
  let ht := kramer_conjugate_integral v d h B hB a ha hn σ
  let τ := kramerResidueAut v d h B hB σ ht
  have htr (x : L) (hx : x ∈ B) (hy : σ x ∈ B) :
      τ (IsLocalRing.residue B ⟨x,hx⟩) = IsLocalRing.residue B ⟨σ x,hy⟩ := rfl
  refine ⟨τ,?_,htr⟩
  intro he
  have hr := kramer_root_integral v d h B hB a ha
  let z : B := ⟨r,hr⟩
  let β := IsLocalRing.residue B z
  have hx := htr r hr ((ht _).mpr hr)
  rw [he] at hx
  have hx' : β = IsLocalRing.residue B (-z) := hx.trans (congrArg _ (Subtype.ext (quadraticRoot_aut_neg d h σ hσ)))
  rw [map_neg] at hx'
  have hz : β^2 = (g) (φ a) := by
    rw [←map_pow]
    change IsLocalRing.residue B (z^2) = IsLocalRing.residue B (kramerIntegralMap v d h B hB a)
    exact congrArg _ (Subtype.ext ((quadraticRoot_sq d h).trans (congrArg i ha.symm)))
  have hk := h₂'
  have h₂ : (2:T) ≠ 0 := by exact_mod_cast ((_root_.map_ne_zero (g)).mpr hk)
  have hβ : β = 0 := (mul_eq_zero.mp (show 2 * β = 0 by linear_combination hx')).resolve_left h₂
  rw [hβ,zero_pow (by decide : 2 ≠ 0)] at hz
  have hz' := (map_eq_zero (g)).mp hz.symm
  exact hn ⟨0,by rw [hz',zero_mul]⟩

end SelmerRank.HigherRecord

