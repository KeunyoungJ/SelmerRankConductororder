import SelmerRank.LocalVectorResidue
import SelmerRank.QuarticSingularCount
import SelmerRank.QuarticFirstOrder

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField

namespace SelmerRank
variable {R : Type}

def BinaryQuartic.coeffEquiv : (Fin 5 → R) ≃ BinaryQuartic R where
  toFun := BinaryQuartic.ofCoeffs
  invFun := BinaryQuartic.coeffs
  left_inv := BinaryQuartic.coeffs_ofCoeffs
  right_inv := BinaryQuartic.ofCoeffs_coeffs

variable [CommRing R]

theorem BinaryQuartic.map_gradientDisc {S : Type} [CommRing S] (f : BinaryQuartic R)
    (φ : R →+* S) (i : Fin 5) : (f.map φ).gradientDisc i = φ (f.gradientDisc i) := by
  fin_cases i <;> simp [gradientDisc,gradientI,gradientJ,BinaryQuartic.map,I,J,map_ofNat]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticSingularResidueRegion : Set (Fin 5 → LocalIntegers v) :=
  {x | (BinaryQuartic.ofCoeffs (localVectorFieldResidue v 5 x)).IsSingularDiscriminant}

theorem quarticSingularResidueRegion_iff (x : Fin 5 → LocalIntegers v) :
    x ∈ quarticSingularResidueRegion v ↔
      (BinaryQuartic.ofCoeffs x).discInvariant ∈ localResidueIdeal v 1 ∧
        ∀ i : Fin 5, (BinaryQuartic.ofCoeffs x).gradientDisc i ∈ localResidueIdeal v 1 := by
  let f := BinaryQuartic.ofCoeffs x
  let φ := IsLocalRing.residue (LocalIntegers v)
  change (f.map φ).IsSingularDiscriminant ↔ _
  unfold BinaryQuartic.IsSingularDiscriminant
  rw [BinaryQuartic.map_discInvariant]
  simp_rw [BinaryQuartic.map_gradientDisc]
  rw [localResidueIdeal_one]
  exact and_congr (IsLocalRing.residue_eq_zero_iff _) (forall_congr' fun i =>
    IsLocalRing.residue_eq_zero_iff _)

/-- The actual product Haar measure of the binary quartic singular
discriminant residue condition, uniformly outside 2 and 3. -/
theorem quarticSingularResidueRegion_mass (hv : (6:𝓞 K) ∉ v.asIdeal) :
    (localVectorHaar v 5).real (quarticSingularResidueRegion v) ≤ 7/primeNorm v^2 := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  let S := (Finset.univ.filter fun f : BinaryQuartic (LocalResidue v) =>
    f.IsSingularDiscriminant).map BinaryQuartic.coeffEquiv.symm.toEmbedding
  have he : quarticSingularResidueRegion v =
      localVectorFieldResidue v 5 ⁻¹' (S : Set _) := by
    ext x
    change (BinaryQuartic.ofCoeffs (localVectorFieldResidue v 5 x)).IsSingularDiscriminant ↔
      localVectorFieldResidue v 5 x ∈ S
    constructor
    · intro h
      apply Finset.mem_map.mpr
      exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
        BinaryQuartic.coeffs_ofCoeffs _⟩
    · intro h
      obtain ⟨f,hf,he⟩ := Finset.mem_map.mp h
      change f.coeffs = _ at he
      rw [← he,BinaryQuartic.ofCoeffs_coeffs]
      exact (Finset.mem_filter.mp hf).2
  have hcount : S.card ≤ 7*(Fintype.card (LocalResidue v))^3 := by
    rw [Finset.card_map]
    exact quartic_singular_count (tameResidue_two_ne_zero v hv) (tameResidue_three_ne_zero v hv)
  have hq : (Fintype.card (LocalResidue v):ℝ) = primeNorm v := by
    rw [← Nat.card_eq_fintype_card,localResidueField_card]
    rfl
  rw [he]
  calc
    _ ≤ S.card/primeNorm v^5 := localVectorFieldResidue_mass_le v 5 S
    _ ≤ 7*primeNorm v^3/primeNorm v^5 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (primeNorm_pos v).le _)
      rw [← hq]
      exact_mod_cast hcount
    _ = _ := by field_simp [(primeNorm_pos v).ne']

end SelmerRank
