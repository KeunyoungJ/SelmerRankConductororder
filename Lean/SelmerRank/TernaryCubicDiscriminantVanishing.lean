import SelmerRank.TernaryCubicDiscriminantNormalization

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem matrix_det_zero_of_small_row_support {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (S T : Finset ι) (hcard : T.card<S.card)
    (h : ∀ i∈S,∀ j∉T,M i j=0) : M.det=0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hs : ∃ i∈S,σ.symm i∉T := by
    by_contra! hn
    have hsub : S.image σ.symm⊆T := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact hn i hi
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.symm.injective] at hc
    omega
  obtain ⟨i,hi,hti⟩ := hs
  have hz : M (σ (σ.symm i)) (σ.symm i)=0 := by rw [Equiv.apply_symm_apply]; exact h i hi _ hti
  rw [Finset.prod_eq_zero (f:=fun j=>M (σ j) j) (Finset.mem_univ (σ.symm i)) hz,smul_zero]

/-- The singular first-coordinate pattern kills the actual determinant
over an arbitrary commutative ring, hence also modulo prime powers. -/
theorem ternaryCubicDiscriminant_zero_first (a : Fin 10→R)
    (h0 : a 0=0) (h1 : a 1=0) (h2 : a 2=0) :
    ternaryCubicDiscriminant a=0 := by
  unfold ternaryCubicDiscriminant
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro i
  fin_cases i <;> simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,h0,h1,h2]

/-- A cubic divisible by z has a vanishing discriminant. Four of the
six derivative rows have support in just the three monomials containing z. -/
theorem ternaryCubicDiscriminant_zero_line (a : Fin 10→R)
    (h0 : a 0=0) (h1 : a 1=0) (h3 : a 3=0) (h6 : a 6=0) :
    ternaryCubicDiscriminant a=0 := by
  unfold ternaryCubicDiscriminant
  let S : Finset (Fin 6) := {0,1,3,4}
  let T : Finset (Fin 6) := {2,4,5}
  apply matrix_det_zero_of_small_row_support _ S T (by decide)
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> simp [S,T] at hi hj <;>
    simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,ternaryCubicHessianCoeffs,h0,h1,h3,h6]

theorem ternaryCubicDiscriminant_mem_first (a : Fin 10→R) (I : Ideal R)
    (h0 : a 0∈I) (h1 : a 1∈I) (h2 : a 2∈I) :
    ternaryCubicDiscriminant a∈I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,ternaryCubicDiscriminant_map]
  exact ternaryCubicDiscriminant_zero_first _
    (Ideal.Quotient.eq_zero_iff_mem.mpr h0) (Ideal.Quotient.eq_zero_iff_mem.mpr h1)
    (Ideal.Quotient.eq_zero_iff_mem.mpr h2)

theorem ternaryCubicDiscriminant_mem_line (a : Fin 10→R) (I : Ideal R)
    (h0 : a 0∈I) (h1 : a 1∈I) (h3 : a 3∈I) (h6 : a 6∈I) :
    ternaryCubicDiscriminant a∈I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,ternaryCubicDiscriminant_map]
  exact ternaryCubicDiscriminant_zero_line _
    (Ideal.Quotient.eq_zero_iff_mem.mpr h0) (Ideal.Quotient.eq_zero_iff_mem.mpr h1)
    (Ideal.Quotient.eq_zero_iff_mem.mpr h3) (Ideal.Quotient.eq_zero_iff_mem.mpr h6)

end SelmerRank
