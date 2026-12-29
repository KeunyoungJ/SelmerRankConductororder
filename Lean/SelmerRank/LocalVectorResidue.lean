import SelmerRank.TameResidueField
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localVectorHaar (n : ℕ) : Measure (Fin n → LocalIntegers v) :=
  Measure.pi fun _ : Fin n => localHaar v

instance (n : ℕ) : IsProbabilityMeasure (localVectorHaar v n) := by
  unfold localVectorHaar
  infer_instance

def localVectorResidue (n k : ℕ) (x : Fin n → LocalIntegers v) :
    Fin n → LocalIntegers v ⧸ localResidueIdeal v k :=
  fun i => Ideal.Quotient.mk _ (x i)

theorem localVectorResidue_fiber_mass (n k : ℕ)
    (a : Fin n → LocalIntegers v ⧸ localResidueIdeal v k) :
    (localVectorHaar v n).real (localVectorResidue v n k ⁻¹' {a}) =
      1/primeNorm v^(k*n) := by
  have he : localVectorResidue v n k ⁻¹' {a} =
      Set.pi univ (fun i => Ideal.Quotient.mk (localResidueIdeal v k) ⁻¹' {a i}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_pi,mem_univ,true_implies]
    exact funext_iff
  rw [he,localVectorHaar,Measure.real_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [← Measure.real_def,localResidue_fiber_mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    div_pow,one_pow,pow_mul]

theorem localResidueField_fiber_mass (a : LocalResidue v) :
    (localHaar v).real (IsLocalRing.residue (LocalIntegers v) ⁻¹' {a}) = 1/primeNorm v := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective a
  have he : IsLocalRing.residue (LocalIntegers v) ⁻¹' {a} =
      Ideal.Quotient.mk (localResidueIdeal v 1) ⁻¹' {Ideal.Quotient.mk _ x} := by
    ext y
    simp only [mem_preimage,mem_singleton_iff,← hx]
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (LocalIntegers v)) y =
      Ideal.Quotient.mk _ x ↔ _
    rw [Ideal.Quotient.eq,Ideal.Quotient.eq,localResidueIdeal_one]
  rw [he,localResidue_fiber_mass,pow_one]

def localVectorFieldResidue (n : ℕ) (x : Fin n → LocalIntegers v) : Fin n → LocalResidue v :=
  fun i => IsLocalRing.residue (LocalIntegers v) (x i)

theorem localVectorFieldResidue_fiber_mass (n : ℕ) (a : Fin n → LocalResidue v) :
    (localVectorHaar v n).real (localVectorFieldResidue v n ⁻¹' {a}) = 1/primeNorm v^n := by
  have he : localVectorFieldResidue v n ⁻¹' {a} =
      Set.pi univ (fun i => IsLocalRing.residue (LocalIntegers v) ⁻¹' {a i}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_pi,mem_univ,true_implies]
    exact funext_iff
  rw [he,localVectorHaar,Measure.real_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [← Measure.real_def,localResidueField_fiber_mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    div_pow,one_pow]

theorem localVectorFieldResidue_mass_le (n : ℕ) (S : Finset (Fin n → LocalResidue v)) :
    (localVectorHaar v n).real (localVectorFieldResidue v n ⁻¹' (S : Set _)) ≤
      S.card / primeNorm v^n := by
  have he : localVectorFieldResidue v n ⁻¹' (S : Set _) =
      ⋃ a ∈ S, localVectorFieldResidue v n ⁻¹' {a} := by
    ext x
    simp
  rw [he]
  calc
    _ ≤ ∑ a ∈ S, (localVectorHaar v n).real (localVectorFieldResidue v n ⁻¹' {a}) :=
      measureReal_biUnion_finset_le _ _
    _ = _ := by simp [localVectorFieldResidue_fiber_mass,nsmul_eq_mul,div_eq_mul_inv]

end SelmerRank
