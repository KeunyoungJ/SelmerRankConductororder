import SelmerRank.LocalVectorResidue

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localVectorResidue_surjective (n k : ℕ) :
    Function.Surjective (localVectorResidue v n k) := by
  intro a
  choose x hx using fun i=>Ideal.Quotient.mk_surjective (a i)
  exact ⟨x,funext hx⟩

theorem localVectorResidue_fiber_measurable (n k : ℕ)
    (a : Fin n→LocalIntegers v ⧸ localResidueIdeal v k) :
    MeasurableSet (localVectorResidue v n k ⁻¹' {a}) := by
  have he : localVectorResidue v n k ⁻¹' {a} =
      Set.pi univ (fun i=>Ideal.Quotient.mk (localResidueIdeal v k) ⁻¹' {a i}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_pi,mem_univ,true_implies]
    exact funext_iff
  rw [he]
  exact MeasurableSet.pi (Set.to_countable _) fun i _=>(localResidue_fiber_open v k (a i)).measurableSet

theorem localVectorResidue_preimage_mass (n k : ℕ)
    (S : Finset (Fin n→LocalIntegers v ⧸ localResidueIdeal v k)) :
    (localVectorHaar v n).real (localVectorResidue v n k ⁻¹' (S:Set _)) =
      S.card/primeNorm v^(k*n) := by
  have he : localVectorResidue v n k ⁻¹' (S:Set _) =
      ⋃ a : S, localVectorResidue v n k ⁻¹' {a.val} := by ext x; simp
  rw [he,measureReal_iUnion_fintype (fun a b hab=>(Set.disjoint_singleton.mpr
    (fun h=>hab (Subtype.ext h))).preimage _) (fun a=>localVectorResidue_fiber_measurable v n k a.val)]
  simp_rw [localVectorResidue_fiber_mass]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,mul_one_div]

end SelmerRank
