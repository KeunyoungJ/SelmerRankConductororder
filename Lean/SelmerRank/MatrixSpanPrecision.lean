import SelmerRank.MatrixSpanLocalIntegral
import SelmerRank.LocalIntegerCartan

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {m n : ℕ}

theorem localMatrix_mul_bound_left (A B : Matrix (Fin n) (Fin n) (LocalField v))
    (r : WithZero (Multiplicative ℤ)) (hA : ∀ i j,localValuation v (A i j)≤1)
    (hB : ∀ i j,localValuation v (B i j)≤r) :
    ∀ i j,localValuation v ((A*B) i j)≤r := by
  intro i j
  rw [Matrix.mul_apply]
  apply (localValuation v).map_sum_le
  intro k _
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hA i k)).trans (hB k j)

theorem localMatrix_mul_bound_right (A B : Matrix (Fin n) (Fin n) (LocalField v))
    (r : WithZero (Multiplicative ℤ)) (hA : ∀ i j,localValuation v (A i j)≤r)
    (hB : ∀ i j,localValuation v (B i j)≤1) :
    ∀ i j,localValuation v ((A*B) i j)≤r := by
  intro i j
  rw [Matrix.mul_apply]
  apply (localValuation v).map_sum_le
  intro k _
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (hB k j)).trans (hA i k)

theorem matrixSpanTransform_bound (A : Fin m→Matrix (Fin n) (Fin n) (LocalField v))
    (g : Matrix (Fin m) (Fin m) (LocalField v)) (h : Matrix (Fin n) (Fin n) (LocalField v))
    (r : WithZero (Multiplicative ℤ)) (hA : ∀ i j k,localValuation v (A i j k)≤r)
    (hg : localGL v g) (hh : localGL v h) :
    ∀ i j k,localValuation v (matrixSpanTransform A g h i j k)≤r := by
  intro i
  unfold matrixSpanTransform
  apply localMatrix_mul_bound_right v _ _ r _ hh.1
  apply localMatrix_mul_bound_left v _ _ r (fun j k=>hh.1 k j)
  intro j k
  rw [Matrix.sum_apply]
  apply (localValuation v).map_sum_le
  intro l _
  rw [Matrix.smul_apply,smul_eq_mul,map_mul]
  exact (mul_le_of_le_one_left zero_le (hg.1 l i)).trans (hA l j k)

/-- In the determinant-character-one diagonal part, bounded relative
exponents force a uniform lower bound on every actual tensor weight. -/
theorem matrixSpanCartan_weight_lower {m n k d : ℕ} (hm : 0<m) (hkn : n*k=2*m)
    (p : Fin m→ℤ) (q : Fin n→ℤ) (p₀ q₀ : ℤ)
    (hp : ∀ i,p₀≤p i ∧ p i≤p₀+d) (hq : ∀ i,q₀≤q i ∧ q i≤q₀+d)
    (hdet : (∑ i,p i)+(k:ℤ)*(∑ i,q i)=0) (i : Fin m) (j l : Fin n) :
    -(3*(d:ℤ))≤p i+q j+q l := by
  have hp' : (∑ i,p i)≤(m:ℤ)*(p₀+d) := by
    calc
      _ ≤ ∑ _i : Fin m,(p₀+d) := Finset.sum_le_sum fun i _=>(hp i).2
      _ = _ := by simp
  have hq' : (∑ i,q i)≤(n:ℤ)*(q₀+d) := by
    calc
      _ ≤ ∑ _i : Fin n,(q₀+d) := Finset.sum_le_sum fun i _=>(hq i).2
      _ = _ := by simp
  have he : (n:ℤ)*k=2*(m:ℤ) := by exact_mod_cast hkn
  have h : 0≤(m:ℤ)*(p₀+2*q₀+3*d) := by
    calc
      0 = (∑ i,p i)+(k:ℤ)*(∑ i,q i) := hdet.symm
      _ ≤ (m:ℤ)*(p₀+d)+(k:ℤ)*((n:ℤ)*(q₀+d)) := add_le_add hp' (mul_le_mul_of_nonneg_left hq' (by positivity))
      _ = _ := by
        rw [show (k:ℤ)*((n:ℤ)*(q₀+d))=((n:ℤ)*k)*(q₀+d) by ring,he]
        ring
  have hm' : (0:ℤ)<m := by exact_mod_cast hm
  have h' := (mul_nonneg_iff_of_pos_left hm').mp h
  linarith only [h',(hp i).1,(hq j).1,(hq l).1]

theorem matrixSpanTransform_diagonal_integral_of_bound (A : Fin m→Matrix (Fin n) (Fin n) (LocalField v))
    (p : Fin m→ℤ) (q : Fin n→ℤ) (j : ℕ)
    (hA : ∀ i r s,localValuation v (A i r s)≤residueThreshold j)
    (hw : ∀ i r s,-(j:ℤ)≤p i+q r+q s) :
    localSpanIntegral v (matrixSpanTransform A (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q)) := by
  intro i r s
  rw [localIntegerCartanDiagonal,localIntegerCartanDiagonal,matrixSpanTransform_diagonal]
  simp only [map_mul,localUniformizerIntPow_value]
  rw [← WithZero.exp_add,← WithZero.exp_add]
  calc
    _ ≤ WithZero.exp (-p i+ -q r+ -q s)*residueThreshold j := mul_le_mul_of_nonneg_left (hA i r s) zero_le
    _ ≤ 1 := by
      rw [residueThreshold,← WithZero.exp_add,← WithZero.exp_zero,WithZero.exp_le_exp]
      linarith only [hw i r s]

theorem matrixSpanTransform_sub (A B : Fin m→Matrix (Fin n) (Fin n) (LocalField v))
    (g : Matrix (Fin m) (Fin m) (LocalField v)) (h : Matrix (Fin n) (Fin n) (LocalField v)) :
    matrixSpanTransform (A-B) g h=matrixSpanTransform A g h-matrixSpanTransform B g h := by
  funext i
  simp only [matrixSpanTransform,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,Matrix.mul_sub,Matrix.sub_mul]

theorem matrixSpanTransform_integral_of_congruent (A B : Fin m→Matrix (Fin n) (Fin n) (LocalField v))
    (p : Fin m→ℤ) (q : Fin n→ℤ)
    (U V : Matrix (Fin m) (Fin m) (LocalField v)) (W X : Matrix (Fin n) (Fin n) (LocalField v))
    (hU : localGL v U) (hV : localGL v V) (hW : localGL v W) (hX : localGL v X)
    (j : ℕ) (he : ∀ i r s,localValuation v ((A-B) i r s)≤residueThreshold j)
    (hw : ∀ i r s,-(j:ℤ)≤p i+q r+q s)
    (ha : localSpanIntegral v (matrixSpanTransform A
      (U*localIntegerCartanDiagonal v p*V) (W*localIntegerCartanDiagonal v q*X))) :
    localSpanIntegral v (matrixSpanTransform B
      (U*localIntegerCartanDiagonal v p*V) (W*localIntegerCartanDiagonal v q*X)) := by
  have hD := matrixSpanTransform_diagonal_integral_of_bound v (matrixSpanTransform (A-B) U W) p q j
    (matrixSpanTransform_bound v (A-B) U W _ he hU hW) hw
  have hd := matrixSpanTransform_localIntegral v _ V X hD hV.1 hX.1
  rw [matrixSpanTransform_mul,matrixSpanTransform_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    matrixSpanTransform_sub] at hd
  intro i r s
  have hh := hd i r s
  simp only [Pi.sub_apply,Matrix.sub_apply] at hh
  have hv := (localValuation v).map_sub
    (matrixSpanTransform A (U*localIntegerCartanDiagonal v p*V) (W*localIntegerCartanDiagonal v q*X) i r s)
    (matrixSpanTransform A (U*localIntegerCartanDiagonal v p*V) (W*localIntegerCartanDiagonal v q*X) i r s-
      matrixSpanTransform B (U*localIntegerCartanDiagonal v p*V) (W*localIntegerCartanDiagonal v q*X) i r s)
  rw [sub_sub_cancel] at hv
  exact hv.trans (max_le (ha i r s) hh)

end SelmerRank
