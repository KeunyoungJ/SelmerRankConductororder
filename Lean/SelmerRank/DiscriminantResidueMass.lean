import SelmerRank.HomogeneousDiscriminantSeries
import SelmerRank.LocalVectorResidueMass

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def badResidues (j : ℕ) : Finset (Fin (n+1)→LocalIntegers v ⧸ localResidueIdeal v j) :=
  letI := localResidueQuotient_finite v j
  letI := Fintype.ofFinite (LocalIntegers v ⧸ localResidueIdeal v j)
  Finset.univ.filter fun a=>D.eval a=0 ∧
    ((v∉D.exceptionalPlaces K ∧ j=1) → ∀ i,D.gradient i a=0)

theorem mem_badResidues (j : ℕ) (a : Fin (n+1)→LocalIntegers v ⧸ localResidueIdeal v j) :
    a∈D.badResidues v j ↔ D.eval a=0 ∧ ((v∉D.exceptionalPlaces K ∧ j=1) → ∀ i,D.gradient i a=0) := by
  simp [badResidues]

theorem badResidues_preimage (j : ℕ) :
    localVectorResidue v (n+1) j ⁻¹' (D.badResidues v j:Set _)=D.badRegion v j := by
  ext x
  rw [Set.mem_preimage,Finset.mem_coe,D.mem_badResidues]
  change D.eval (fun i=>Ideal.Quotient.mk _ (x i))=0 ∧
    ((v∉D.exceptionalPlaces K ∧ j=1)→∀ i,D.gradient i (fun k=>Ideal.Quotient.mk _ (x k))=0) ↔ _
  change MvPolynomial.eval (fun i=>Ideal.Quotient.mk _ (x i)) (D.poly _)=0 ∧ _ ↔ _
  rw [← D.eval_map,Ideal.Quotient.eq_zero_iff_mem]
  simp_rw [← D.gradient_map,Ideal.Quotient.eq_zero_iff_mem]
  by_cases h : v∉D.exceptionalPlaces K ∧ j=1
  · rw [badRegion,ite_eq_left h,h.2,singularResidueRegion_iff]
    simp [h.1,eval]
  · rw [badRegion,ite_eq_right h]
    simp [h,deepRegion,eval]

theorem badResidues_card (j : ℕ) :
    ((D.badResidues v j).card:ℝ)=primeNorm v^(j*(n+1))*D.badMass v j := by
  have h := localVectorResidue_preimage_mass v (n+1) j (D.badResidues v j)
  rw [D.badResidues_preimage] at h
  change D.badMass v j=_ at h
  rw [h]
  field_simp [show primeNorm v≠0 from (primeNorm_pos v).ne']

end SelmerRank.HomogeneousDiscriminant
