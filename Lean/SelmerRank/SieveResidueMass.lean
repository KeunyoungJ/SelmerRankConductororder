import SelmerRank.FractionalCRT

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical ENNReal Function

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev LocalResiduePair (v : FinitePrime K) (n : ℕ) :=
  (LocalIntegers v ⧸ localResidueIdeal v n) × (LocalIntegers v ⧸ localResidueIdeal v n)

def localPairResidue (v : FinitePrime K) (n : ℕ) (p : LocalIntegers v × LocalIntegers v) :
    LocalResiduePair v n :=
  (Ideal.Quotient.mk _ p.1,Ideal.Quotient.mk _ p.2)

theorem localPairResidue_surjective (v : FinitePrime K) (n : ℕ) :
    Function.Surjective (localPairResidue v n) := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨(a,b),rfl⟩

theorem localResiduePair_card (v : FinitePrime K) (n : ℕ) :
    Nat.card (LocalResiduePair v n) = v.asIdeal.absNorm^(2*n) := by
  rw [Nat.card_prod,localResidueQuotient_card,← pow_add]
  congr 1
  omega

theorem localPairResidue_fiber_measurable (v : FinitePrime K) (n : ℕ) (r : LocalResiduePair v n) :
    MeasurableSet (localPairResidue v n ⁻¹' {r}) := by
  have he : localPairResidue v n ⁻¹' {r} =
      (Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {r.1}) ×ˢ
        (Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {r.2}) := by
    ext p
    simp [localPairResidue,Prod.ext_iff]
  rw [he]
  exact (localResidue_fiber_open v n r.1).measurableSet.prod (localResidue_fiber_open v n r.2).measurableSet

theorem localPairResidue_fiber_mass (v : FinitePrime K) (n : ℕ) (r : LocalResiduePair v n) :
    (localPairHaar v).real (localPairResidue v n ⁻¹' {r}) = 1/(primeNorm v)^(2*n) := by
  have he : localPairResidue v n ⁻¹' {r} =
      (Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {r.1}) ×ˢ
        (Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {r.2}) := by
    ext p
    simp [localPairResidue,Prod.ext_iff]
  rw [he,localPairHaar,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul,← Measure.real_def,← Measure.real_def,
    localResidue_fiber_mass,localResidue_fiber_mass,← mul_div_mul_comm,one_mul,← pow_add]
  congr 2
  omega

theorem localPairResidue_preimage_mass (v : FinitePrime K) (n : ℕ) (R : Finset (LocalResiduePair v n)) :
    (localPairHaar v).real (localPairResidue v n ⁻¹' ↑R) = (R.card:ℝ)/(primeNorm v)^(2*n) := by
  have he : localPairResidue v n ⁻¹' (R : Set (LocalResiduePair v n)) =
      ⋃ r : R, localPairResidue v n ⁻¹' {r.val} := by
    ext p
    simp
  rw [he,measureReal_iUnion_fintype (fun i j hij => (Set.disjoint_singleton.mpr
    (fun h => hij (Subtype.ext h))).preimage _) (fun r => localPairResidue_fiber_measurable v n r.val)]
  simp_rw [localPairResidue_fiber_mass]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,mul_one_div]

def sieveLocalTest (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    Set (LocalIntegers v × LocalIntegers v) :=
  if j = 0 then (localQuotientStratum hC v 0)ᶜ else localQuotientStratum hC v j

theorem sieveLocalTest_mass (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (v : FinitePrime K) (j : ℕ) :
    (localPairHaar v).real (sieveLocalTest hC v j) = signedLocalMass hC v j := by
  by_cases hj : j = 0
  · rw [sieveLocalTest,signedLocalMass,ite_eq_left hj,ite_eq_left hj,sieveNegativeMass,
      measureReal_compl (localQuotientStratum_measurable hC hS v 0)]
    rw [probReal_univ]
    rfl
  · simp [sieveLocalTest,signedLocalMass,hj,localDensity]

def sieveLocalResidues (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) (j : ℕ) :
    Finset (LocalResiduePair v (sievePrecision hC hS hP v j)) := by
  let := localResidueQuotient_finite v (sievePrecision hC hS hP v j)
  exact (Set.toFinite (localPairResidue v (sievePrecision hC hS hP v j) '' sieveLocalTest hC v j)).toFinset

theorem sieveLocalResidues_preimage (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) (j : ℕ) :
    localPairResidue v (sievePrecision hC hS hP v j) ⁻¹' ↑(sieveLocalResidues hC hS hP v j) =
      sieveLocalTest hC v j := by
  ext p
  change (localPairResidue v _ p ∈ sieveLocalResidues hC hS hP v j) ↔ _
  unfold sieveLocalResidues
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨q,hq,he⟩
    have h := sievePrecision_congruent hC hS hP v j p q
      ((localPairCongruent_iff v _ p q).mpr he.symm)
    by_cases hj : j = 0
    · subst j
      simpa [sieveLocalTest] using h.mpr (by simpa [sieveLocalTest] using hq)
    · simpa [sieveLocalTest,hj] using h.mpr (by simpa [sieveLocalTest,hj] using hq)
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem sieveLocalResidues_card (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) (j : ℕ) :
    ((sieveLocalResidues hC hS hP v j).card:ℝ) =
      (primeNorm v)^(2*sievePrecision hC hS hP v j)*signedLocalMass hC v j := by
  have h := localPairResidue_preimage_mass v (sievePrecision hC hS hP v j)
    (sieveLocalResidues hC hS hP v j)
  rw [sieveLocalResidues_preimage,sieveLocalTest_mass hC hS] at h
  exact (eq_div_iff (pow_ne_zero _ (primeNorm_pos v).ne')).mp h |>.symm.trans (mul_comm _ _)

end SelmerRank
