import SelmerRank.RepresentationSpanCongruence

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {m n : ℕ}

theorem matrixSpanTransform_diagonal_residue_bound (A : Fin m→Matrix (Fin n) (Fin n) (LocalField v))
    (p : Fin m→ℤ) (q : Fin n→ℤ) (j l : ℕ)
    (hA : ∀ i r s,localValuation v (A i r s)≤residueThreshold j)
    (hw : ∀ i r s,(l:ℤ)-(j:ℤ)≤p i+q r+q s) :
    ∀ i r s,localValuation v (matrixSpanTransform A
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q) i r s)≤residueThreshold l := by
  intro i r s
  rw [localIntegerCartanDiagonal,localIntegerCartanDiagonal,matrixSpanTransform_diagonal]
  simp only [map_mul,localUniformizerIntPow_value]
  rw [←WithZero.exp_add,←WithZero.exp_add]
  calc
    _ ≤ WithZero.exp (-p i+ -q r+ -q s)*residueThreshold j := mul_le_mul_of_nonneg_left (hA i r s) zero_le
    _ ≤ residueThreshold l := by
      rw [residueThreshold,residueThreshold,←WithZero.exp_add,WithZero.exp_le_exp]
      linarith only [hw i r s]

/-- Cartan denominator precision at the output, including nonzero
residue depths. -/
theorem matrixSpanTransform_residue_bound (A B : Fin m→Matrix (Fin n) (Fin n) (LocalField v))
    (p : Fin m→ℤ) (q : Fin n→ℤ)
    (U V : Matrix (Fin m) (Fin m) (LocalField v)) (W X : Matrix (Fin n) (Fin n) (LocalField v))
    (hU : localGL v U) (hV : localGL v V) (hW : localGL v W) (hX : localGL v X)
    (j l : ℕ) (he : ∀ i r s,localValuation v ((A-B) i r s)≤residueThreshold j)
    (hw : ∀ i r s,(l:ℤ)-(j:ℤ)≤p i+q r+q s) :
    ∀ i r s,localValuation v ((matrixSpanTransform A
      (U*localIntegerCartanDiagonal v p*V) (W*localIntegerCartanDiagonal v q*X)-
      matrixSpanTransform B (U*localIntegerCartanDiagonal v p*V)
        (W*localIntegerCartanDiagonal v q*X)) i r s)≤residueThreshold l := by
  have hD := matrixSpanTransform_diagonal_residue_bound v (matrixSpanTransform (A-B) U W) p q j l
    (matrixSpanTransform_bound v (A-B) U W _ he hU hW) hw
  have hd := matrixSpanTransform_bound v _ V X _ hD hV hX
  rw [matrixSpanTransform_mul,matrixSpanTransform_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
    matrixSpanTransform_sub] at hd
  exact hd

end SelmerRank
