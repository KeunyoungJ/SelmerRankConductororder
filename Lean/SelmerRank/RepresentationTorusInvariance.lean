import SelmerRank.RepresentationTorusStability

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem quadricDiagonalCoordinates_transform (p : (Fin 2→F)×(Fin 4→F)) (a : Fin 20→F) :
    quadricCoordinates (quadricDiagonalCoordinates p a)=
      quadricPairTransform (quadricCoordinates a).1 (quadricCoordinates a).2 (Matrix.diagonal p.1) (Matrix.diagonal p.2) := by
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    rw [(quadricPairTransform_diagonal (quadricCoordinates a).1 (quadricCoordinates a).2 p.1 p.2 i j).1]
    fin_cases i <;> fin_cases j <;> simp [quadricCoordinates,quadricDiagonalCoordinates,quadricTorusIndex,quadricIndexPair] <;> ring_nf <;> simp
  · apply Matrix.ext
    intro i j
    rw [(quadricPairTransform_diagonal (quadricCoordinates a).1 (quadricCoordinates a).2 p.1 p.2 i j).2]
    fin_cases i <;> fin_cases j <;> simp [quadricCoordinates,quadricDiagonalCoordinates,quadricTorusIndex,quadricIndexPair] <;> ring_nf <;> simp

theorem pfaffianDiagonalCoordinates_transform (p : (Fin 5→F)×(Fin 5→F)) (a : Fin 50→F) (i : Fin 50) :
    pfaffianModelCoeff ((pfaffianCoordinateModel a).transform (Matrix.diagonal p.2)
      (Matrix.diagonal p.1)) i.val=pfaffianDiagonalCoordinates p a i := by
  let k := pfaffianTorusIndex i
  have h : (⟨i.val/10%5,Nat.mod_lt _ (by decide)⟩:Fin 5)=k.1 := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)
  unfold pfaffianModelCoeff
  rw [h,AlternatingFive.transform_diagonal_entry]
  have he := pfaffianCoordinateModel_coeff a i
  unfold pfaffianModelCoeff at he
  rw [h] at he
  rw [he]
  rfl

/-- Actual quadric discriminant invariance under determinant-one
diagonal changes, derived from the verified binary resolvent
transformation. -/
theorem quadricDiagonalCoordinates_discriminant [CharZero F]
    (p : (Fin 2→F)×(Fin 4→F)) (a : Fin 20→F)
    (hp : (∏ i,p.1 i)*(∏ i,p.2 i)=1) :
    quadricDiscriminant (quadricDiagonalCoordinates p a)=quadricDiscriminant a := by
  unfold quadricDiscriminant
  rw [quadricDiagonalCoordinates_transform]
  have h := quadricPairTransform_invariants (quadricCoordinates a).1 (quadricCoordinates a).2
    (Matrix.diagonal p.1) (Matrix.diagonal p.2) (by simpa only [Matrix.det_diagonal] using hp)
  rw [BinaryQuartic.discInvariant,BinaryQuartic.discInvariant,h.1,h.2]

/-- Published invariant determinant identity for the Pfaffian model:
Fisher §8, following Algorithm 8.5, and Theorem 4.4. The determinant
is a fixed scalar multiple of the degree-sixty invariant. -/
def FisherPfaffianDiagonalInvariantInput : Prop :=
  ∀ (p : (Fin 5→ℚ)×(Fin 5→ℚ)) (a : Fin 50→ℚ),
    (∏ i,p.1 i)=1→(∏ i,p.2 i)=1→
      pfaffianDiscriminant (pfaffianDiagonalCoordinates p a)=pfaffianDiscriminant a

theorem quadricTorusWeightZero : TorusWeightZero (quadricDiscriminantPolynomial ℤ) quadricIntegerWeight := by
  apply torusWeightZero_of_rational_invariant
  intro l a
  rw [quadricDiscriminantPolynomial_map,quadricDiscriminantPolynomial_eval,quadricDiscriminantPolynomial_eval]
  simp_rw [← quadricRationalTorusPair_action]
  exact quadricDiagonalCoordinates_discriminant _ _ (by rw [(quadricRationalTorusPair_det l).1,
    (quadricRationalTorusPair_det l).2,mul_one])

theorem pfaffianTorusWeightZero (h : FisherPfaffianDiagonalInvariantInput) :
    TorusWeightZero pfaffianDiscriminantPolynomial pfaffianIntegerWeight := by
  apply torusWeightZero_of_rational_invariant
  intro l a
  rw [pfaffianDiscriminantPolynomial_eval,pfaffianDiscriminantPolynomial_eval]
  simp_rw [← pfaffianRationalTorusPair_action]
  exact h _ _ (pfaffianRationalTorusPair_det l).1 (pfaffianRationalTorusPair_det l).2

end SelmerRank
