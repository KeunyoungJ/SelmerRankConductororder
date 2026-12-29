import SelmerRank.QuadricSingularCount
import SelmerRank.QuadricSmoothMass

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set Polynomial
open scoped Classical NumberField

namespace SelmerRank

variable {R S : Type} [CommRing R] [CommRing S]

theorem quadricDiscriminantPolynomial_map (φ : R →+* S) :
    MvPolynomial.map φ (quadricDiscriminantPolynomial R)=quadricDiscriminantPolynomial S := by
  rw [quadricDiscriminantPolynomial,quadricDiscriminant_map,quadricDiscriminantPolynomial]
  congr 1
  funext i
  simp

theorem quadricGradient_map (φ : R →+* S) (i : Fin 20) (x : Fin 20 → R) :
    φ (quadricGradient i x)=quadricGradient i (fun j=>φ (x j)) := by
  unfold quadricGradient
  rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id,
    MvPolynomial.eval₂_eq_eval_map,← MvPolynomial.pderiv_map,quadricDiscriminantPolynomial_map]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quadricSingularResidueRegion : Set (Fin 20 → LocalIntegers v) :=
  {x | quadricSingularDiscriminant (localVectorFieldResidue v 20 x)}

theorem quadricSingularResidueRegion_iff (x : Fin 20 → LocalIntegers v) :
    x ∈ quadricSingularResidueRegion v ↔
      quadricDiscriminant x ∈ localResidueIdeal v 1 ∧
        ∀ i : Fin 20, quadricGradient i x ∈ localResidueIdeal v 1 := by
  change quadricSingularDiscriminant (fun i=>IsLocalRing.residue (LocalIntegers v) (x i)) ↔ _
  unfold quadricSingularDiscriminant
  rw [← quadricDiscriminant_map]
  simp_rw [← quadricGradient_map]
  rw [localResidueIdeal_one]
  exact and_congr (IsLocalRing.residue_eq_zero_iff _) (forall_congr' fun i=>
    IsLocalRing.residue_eq_zero_iff _)

theorem quadricSingularResidueRegion_mass (hv : (6:𝓞 K)∉v.asIdeal)
    (hres : (quadricSquarefreeIntegerResultant:LocalResidue v)≠0) :
    (localVectorHaar v 20).real (quadricSingularResidueRegion v) ≤
      24*quadricResultantDegree/primeNorm v^2 := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  let S := Finset.univ.filter fun x : Fin 20 → LocalResidue v=>quadricSingularDiscriminant x
  have he : quadricSingularResidueRegion v = localVectorFieldResidue v 20 ⁻¹' (S : Set _) := by
    ext x
    simp [quadricSingularResidueRegion,S]
  have hgood : (65229815808:LocalResidue v)≠0 := by
    rw [show (65229815808:LocalResidue v)=2^28*3^5 by ring]
    exact mul_ne_zero (pow_ne_zero _ (tameResidue_two_ne_zero v hv)) (pow_ne_zero _ (tameResidue_three_ne_zero v hv))
  have hcount := quadricSingular_count hgood hres
  have hq : (Fintype.card (LocalResidue v):ℝ)=primeNorm v := by
    rw [← Nat.card_eq_fintype_card,localResidueField_card]
    rfl
  rw [he]
  calc
    _ ≤ S.card/primeNorm v^20 := localVectorFieldResidue_mass_le v 20 S
    _ ≤ 24*quadricResultantDegree*primeNorm v^18/primeNorm v^20 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (primeNorm_pos v).le _)
      rw [← hq]
      exact_mod_cast hcount
    _ = _ := by field_simp [(primeNorm_pos v).ne']

end SelmerRank
