import SelmerRank.CubicForbiddenPatterns
import SelmerRank.RepresentationTorusFactors

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank

def cubicCoefficientExponents : Fin 10→Fin 3→ℕ :=
  ![![3,0,0],![2,1,0],![2,0,1],![1,2,0],![1,1,1],![1,0,2],
    ![0,3,0],![0,2,1],![0,1,2],![0,0,3]]

def cubicCoefficientMonomial (i : Fin 10) : Fin 3→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (cubicCoefficientExponents i)

theorem cubicCoefficientExponents_injective : Function.Injective cubicCoefficientExponents := by decide

theorem cubicCoefficientMonomial_injective : Function.Injective cubicCoefficientMonomial :=
  Finsupp.equivFunOnFinite.symm.injective.comp cubicCoefficientExponents_injective

theorem cubicCoefficientMonomial_degree (i : Fin 10) : (cubicCoefficientMonomial i).degree=3 := by
  rw [Finsupp.degree_eq_sum]
  change ∑ j,cubicCoefficientExponents i j=3
  fin_cases i <;> decide

theorem cubicCoefficientMonomial_complete (m : Fin 3→₀ℕ) (hm : m.degree=3) :
    ∃ i,cubicCoefficientMonomial i=m := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at hm
  have hcases : (m 0=3 ∧ m 1=0 ∧ m 2=0) ∨
    (m 0=2 ∧ m 1=1 ∧ m 2=0) ∨ (m 0=2 ∧ m 1=0 ∧ m 2=1) ∨
    (m 0=1 ∧ m 1=2 ∧ m 2=0) ∨ (m 0=1 ∧ m 1=1 ∧ m 2=1) ∨
    (m 0=1 ∧ m 1=0 ∧ m 2=2) ∨ (m 0=0 ∧ m 1=3 ∧ m 2=0) ∨
    (m 0=0 ∧ m 1=2 ∧ m 2=1) ∨ (m 0=0 ∧ m 1=1 ∧ m 2=2) ∨
    (m 0=0 ∧ m 1=0 ∧ m 2=3) := by omega
  have eq (i : Fin 10) (h0 : cubicCoefficientMonomial i 0=m 0)
      (h1 : cubicCoefficientMonomial i 1=m 1) (h2 : cubicCoefficientMonomial i 2=m 2) :
      cubicCoefficientMonomial i=m := by
    apply Finsupp.ext
    intro j
    fin_cases j <;> assumption
  rcases hcases with h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,eq 0 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨1,eq 1 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨2,eq 2 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨3,eq 3 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨4,eq 4 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨5,eq 5 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨6,eq 6 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨7,eq 7 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨8,eq 8 h.1.symm h.2.1.symm h.2.2.symm⟩
  · exact ⟨9,eq 9 h.1.symm h.2.1.symm h.2.2.symm⟩

variable {R : Type} [CommRing R]

theorem ternaryCubicOfCoeffs_sum (a : Fin 10→R) :
    ternaryCubicOfCoeffs a=∑ i, MvPolynomial.monomial (cubicCoefficientMonomial i) (a i) := by
  simp only [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Fin.sum_univ_succ,Fin.prod_univ_succ]
  simp [ternaryCubicOfCoeffs,cubicCoefficientMonomial,cubicCoefficientExponents]
  ring

theorem ternaryCubicOfCoeffs_homogeneous (a : Fin 10→R) : (ternaryCubicOfCoeffs a).IsHomogeneous 3 := by
  rw [ternaryCubicOfCoeffs_sum]
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_monomial _ (cubicCoefficientMonomial_degree i)

theorem ternaryCubicOfCoeffs_coeff (a : Fin 10→R) (i : Fin 10) :
    (ternaryCubicOfCoeffs a).coeff (cubicCoefficientMonomial i)=a i := by
  rw [ternaryCubicOfCoeffs_sum,MvPolynomial.coeff_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [MvPolynomial.coeff_monomial,ite_eq_right (fun h=>hj (cubicCoefficientMonomial_injective h))]
  · simp

variable {F : Type} [Field F]

def TernaryCubic.coordinates (f : TernaryCubic F) : Fin 10→F :=
  fun i=>f.val.coeff (cubicCoefficientMonomial i)

def TernaryCubic.ofCoordinates (a : Fin 10→F) : TernaryCubic F :=
  ⟨ternaryCubicOfCoeffs a,ternaryCubicOfCoeffs_homogeneous a⟩

theorem TernaryCubic.coordinates_ofCoordinates (a : Fin 10→F) :
    (TernaryCubic.ofCoordinates a).coordinates=a :=
  funext (ternaryCubicOfCoeffs_coeff a)

theorem TernaryCubic.ofCoordinates_coordinates (f : TernaryCubic F) :
    TernaryCubic.ofCoordinates f.coordinates=f := by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree=3
  · obtain ⟨i,rfl⟩ := cubicCoefficientMonomial_complete m hm
    exact ternaryCubicOfCoeffs_coeff f.coordinates i
  · have h₁ : (ternaryCubicOfCoeffs f.coordinates).coeff m=0 := by
      by_contra h
      apply hm
      rw [Finsupp.degree_eq_weight_one,← Pi.one_def]
      exact (ternaryCubicOfCoeffs_homogeneous f.coordinates) h
    have h₂ : f.val.coeff m=0 := by
      by_contra h
      apply hm
      rw [Finsupp.degree_eq_weight_one,← Pi.one_def]
      exact f.property h
    exact h₁.trans h₂.symm

end SelmerRank
