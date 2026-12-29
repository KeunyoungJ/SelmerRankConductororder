import SelmerRank.SelectedRecordPrecision
import SelmerRank.PfaffianSmoothPrecision

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The same actual record modulus controls both the full level-five
admissible coset set and its smooth arrival subset. -/
theorem pfaffian_selectedRecord_cosets (hs : PfaffianFiniteDiagonalStabilizerInput)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput) :
    ∃ c : ℕ,0<c ∧∀ (S T : Finset (FinitePrime K)) (x y : HomogeneousDiscriminant.AdelicVectors K 50)
      (v : FinitePrime K),
      v∈S∪idealPrimeSupport ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) →
      (pfaffianScaledDiscriminantData hD).eval (x v)≠0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) c v) →
      admissiblePfaffianCosets v (x v)=admissiblePfaffianCosets v (y v) ∧
      smoothAdmissiblePfaffianCosets v hD (x v)=smoothAdmissiblePfaffianCosets v hD (y v) := by
  obtain ⟨C,hC,hfull⟩ := admissiblePfaffianCosets_eq_of_congruent (K:=K) hs hInv
  obtain ⟨C',hC',hsmooth⟩ := smoothAdmissiblePfaffianCosets_eq_of_congruent (K:=K) hs hInv hD
  let c := max C C'
  refine ⟨c,hC.trans_le (le_max_left _ _),?_⟩
  intro S T x y v hv hx he
  rw [pfaffianScaledDiscriminantData_eval,←pfaffianIntegralPolynomialValue_eq_disc v] at hx
  have ⟨hconst,hx'⟩ := mul_ne_zero_iff.mp hx
  have horder : pfaffianDiscriminantOrder v (x v)≤localNatOrder v ((pfaffianScaledDiscriminantData hD).eval (x v)) := by
    rw [pfaffianScaledDiscriminantData_eval,←pfaffianIntegralPolynomialValue_eq_disc v,
      localNatOrder_mul_of_ne_zero v _ _ hconst hx']
    unfold pfaffianDiscriminantOrder
    omega
  have hj : c*(pfaffianDiscriminantOrder v (x v)+1)≤
      recordPrecisionOrder S ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) c v := by
    rw [(pfaffianScaledDiscriminantData hD).selectedRecord_precision S T x c v hv]
    exact Nat.mul_le_mul_left c (by omega)
  exact ⟨hfull v (x v) (y v) hx' _ ((Nat.mul_le_mul_right _ (le_max_left C C')).trans hj) he,
    hsmooth v (x v) (y v) hx' _ ((Nat.mul_le_mul_right _ (le_max_right C C')).trans hj) he⟩

end SelmerRank
