import SelmerRank.HigherLowRow
import SelmerRank.LocalIntegerCartan

/-! An integral pair with low discriminant cannot have a nonconstant
Cartan list after a projectively integral pencil change. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local instance lowCartanChar : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem low_cartan_cases (s : ℤ) (q : Fin 4 → ℤ) (hq : Monotone q) (hd : 2*s + ∑ i,q i = 0) :
    (∀ i, q i = q 0) ∨ s+2*q 1 < 0 ∨ (s+q 0+q 2 < 0 ∧ s+2*q 0 ≤ -2) := by
  rw [Fin.sum_univ_four] at hd
  have h₁ := hq (show (0:Fin 4) ≤ 1 by decide)
  have h₂ := hq (show (1:Fin 4) ≤ 2 by decide)
  have h₃ := hq (show (2:Fin 4) ≤ 3 by decide)
  by_cases h : q 0 = q 3
  · exact Or.inl fun i => le_antisymm ((hq (show i ≤ 3 from Fin.le_last i)).trans_eq h.symm)
      (hq (Fin.zero_le i))
  · right
    by_cases h₀ : s+2*q 1 < 0
    · exact Or.inl h₀
    right
    have h₄ : q 0 < q 1 := by omega
    omega

theorem low_cartan_entry (s : ℤ) (q : Fin 4 → ℤ) (x : Fin 20 → O)
    (h : localVectorIntegral v (quadricVectorTransform ((O).subtype ∘ x)
      (localUniformizerIntPow v s • 1) (localIntegerCartanDiagonal v q)))
    (i j : Fin 4) (n : ℕ) (hn : s+q i+q j ≤ -(n:ℤ)) :
    (quadricCoordinates x).1 i j ∈ localResidueIdeal v n ∧
      (quadricCoordinates x).2 i j ∈ localResidueIdeal v n := by
  let φ := (O).subtype
  let a := φ ∘ x
  let b := quadricVectorTransform a (localUniformizerIntPow v s • 1) (localIntegerCartanDiagonal v q)
  let w := localValuation v
  have he (r : Fin 2) : w (quadricTensor a r i j) ≤ residueThreshold n := by
    have hh := quadricTensor_localIntegral v b h r i j
    have ht : quadricTensor b r i j =
        localUniformizerIntPow v s * localUniformizerIntPow v (q i) *
          localUniformizerIntPow v (q j) * quadricTensor a r i j := by
      rw [show b = _ from rfl,quadricVectorTransform_tensor,
        show localUniformizerIntPow v s • (1 : Matrix (Fin 2) (Fin 2) F) =
          diagonal (fun _ => localUniformizerIntPow v s) by ext k l; simp [one_apply,diagonal_apply],
        localIntegerCartanDiagonal,matrixSpanTransform_diagonal]
    rw [ht,map_mul,map_mul,map_mul,localUniformizerIntPow_value,localUniformizerIntPow_value,
      localUniformizerIntPow_value,←WithZero.exp_add,←WithZero.exp_add] at hh
    rw [mul_comm,←le_div_iff₀ WithZero.exp_pos] at hh
    refine hh.trans ?_
    rw [←WithZero.exp_zero,←WithZero.exp_sub,residueThreshold,WithZero.exp_le_exp]
    omega
  rw [mem_localResidueIdeal,mem_localResidueIdeal]
  have he₀ := he 0
  have he₁ := he 1
  simp only [a,quadricTensor,ite_true,ite_eq_right (by decide : (1:Fin 2) ≠ 0),
    show φ ∘ x = (fun i => φ (x i)) from rfl,quadricCoordinates_map,Matrix.map_apply] at he₀ he₁
  exact ⟨he₀,he₁⟩

theorem low_cartan_diagonal (s : ℤ) (q : Fin 4 → ℤ) (hq : Monotone q) (hd : 2*s + ∑ i,q i = 0)
    (x : Fin 20 → O) (hx : quadricDiscriminant x ∉ localResidueIdeal v 2)
    (h : localVectorIntegral v (quadricVectorTransform ((O).subtype ∘ x)
      (localUniformizerIntPow v s • 1) (localIntegerCartanDiagonal v q))) :
    ∀ i, q i = q 0 := by
  have hQ : (quadricCoordinates x).1.transpose = (quadricCoordinates x).1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hP : (quadricCoordinates x).2.transpose = (quadricCoordinates x).2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rcases low_cartan_cases s q hq hd with e|e|⟨e,e'⟩
  · exact e
  · have hh (i j : Fin 4) (hi : i.val < 2) (hj : j.val < 2) :=
      low_cartan_entry v s q x h i j 1 (by
        have hi' := hq (show i ≤ 1 from Nat.le_of_lt_succ hi)
        have hj' := hq (show j ≤ 1 from Nat.le_of_lt_succ hj)
        omega)
    exact (hx (low_corner v _ _ (fun i j hi hj => (hh i j hi hj).1)
      (fun i j hi hj => (hh i j hi hj).2) hQ hP)).elim
  · have hh (j : Fin 4) (hj : j.val < 3) :=
      low_cartan_entry v s q x h 0 j 1 (by
        have hj' := hq (show j ≤ 2 from Nat.le_of_lt_succ hj)
        omega)
    have h₀ := low_cartan_entry v s q x h 0 0 2 (by omega)
    exact (hx (low_short_row v _ _ (fun j hj => (hh j hj).1)
      (fun j hj => (hh j hj).2) hQ hP h₀.1 h₀.2)).elim

theorem low_cartan_scalar (s : ℤ) (q : Fin 4 → ℤ) (hq : Monotone q) (hd : 2*s + ∑ i,q i = 0)
    (x : Fin 20 → O) (hx : quadricDiscriminant x ∉ localResidueIdeal v 2)
    (h : localVectorIntegral v (quadricVectorTransform ((O).subtype ∘ x)
      (localUniformizerIntPow v s • 1) (localIntegerCartanDiagonal v q))) :
    localIntegerCartanDiagonal v q = localUniformizerIntPow v (q 0) • (1 : Matrix (Fin 4) (Fin 4) F) := by
  have e := low_cartan_diagonal v s q hq hd x hx h
  ext i j
  simp [localIntegerCartanDiagonal,one_apply,diagonal_apply,e]

theorem low_cartan_span (g : Matrix (Fin 2) (Fin 2) F) (hg : localProjectiveMatrixRel v 1 g) :
    ∃ (s : ℤ) (U : Matrix (Fin 2) (Fin 2) F), localGL v U ∧
      g = U * (localUniformizerIntPow v s • 1) := by
  obtain ⟨z,hz,W,hW,rfl⟩ := hg
  let s := -(localValuation v z).log
  let c := z/localUniformizerIntPow v s
  have hc : localValuation v c = 1 := by
    rw [show c = _ from rfl,map_div₀,localUniformizerIntPow_value,show -s = (localValuation v z).log from by simp [s],
      WithZero.exp_log ((localValuation v).ne_zero_iff.mpr hz),div_self ((localValuation v).ne_zero_iff.mpr hz)]
  refine ⟨s,c • W,⟨?_,?_⟩,?_⟩
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,hc,one_mul]
    exact hW.1 i j
  · rw [det_smul,map_mul,map_pow,hc,one_pow,one_mul,hW.2]
  · rw [one_mul,mul_smul_comm,mul_one,smul_smul,mul_comm _ c]
    congr 1
    exact (div_mul_cancel₀ z (localUniformizerIntPow_ne_zero v s)).symm

theorem low_cartan_det (s : ℤ) (q : Fin 4 → ℤ)
    (U : Matrix (Fin 2) (Fin 2) F) (W X : Matrix (Fin 4) (Fin 4) F)
    (hU : localGL v U) (hW : localGL v W) (hX : localGL v X)
    (hdet : (U * (localUniformizerIntPow v s • 1)).det * (W * localIntegerCartanDiagonal v q * X).det = 1) :
    2*s + ∑ i,q i = 0 := by
  have he := congrArg (localValuation v) hdet
  rw [map_mul,map_one,localMatrix_integer_cartan_det v q W X hW hX,
    det_mul,det_smul,det_one,mul_one,map_mul,hU.2,one_mul,map_pow,Fintype.card_fin,
    localUniformizerIntPow_value,←WithZero.exp_nsmul,nsmul_eq_mul,←WithZero.exp_add,
    ←WithZero.exp_zero,WithZero.exp_injective.eq_iff] at he
  omega

theorem low_quadric_projective (x : Fin 20 → O)
    (hx : quadricDiscriminant x ≠ 0) (ho : localNatOrder v (quadricDiscriminant x) ≤ 1)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F)
    (hd : g.det*h.det = 1)
    (hi : localVectorIntegral v (quadricVectorTransform ((O).subtype ∘ x) g h)) :
    localProjectiveMatrixRel v 1 h := by
  obtain ⟨s,U,hU,rfl⟩ := low_cartan_span v g (span_projective v x hx ho g h hd hi)
  obtain ⟨q,hq,W,X,hW,hX,rfl⟩ := localMatrix_integer_cartan v h (mul_ne_zero_iff.mp (hd.trans_ne one_ne_zero)).2
  let b : Fin 20 → O := fun i => ⟨_,quadricVectorTransform_localIntegral v _ (fun j => (x j).property) U W hU hW i⟩
  have hν := quadricDiscriminantOrder_localGL v x U W hU hW
  dsimp only at hν
  rw [quadricIntegralPolynomialValue_eq_disc,quadricIntegralPolynomialValue_eq_disc] at hν
  have hb : quadricDiscriminant b ∉ localResidueIdeal v 2 := by
    intro h
    rw [mem_localResidueIdeal] at h
    change localValuation v ((quadricDiscriminant b : O) : F) ≤ _ at h
    rw [hν,localNatOrder_val v _ hx,residueThreshold,residueThreshold,WithZero.exp_le_exp] at h
    omega
  have hdiag : localVectorIntegral v (quadricVectorTransform ((O).subtype ∘ b)
      (localUniformizerIntPow v s • 1) (localIntegerCartanDiagonal v q)) := by
    apply (quadricVectorTransform_localIntegral_iff v _ 1 X (localGL_one v) hX).mp
    change localVectorIntegral v (quadricVectorTransform (quadricVectorTransform
      (quadricVectorTransform ((O).subtype ∘ x) U W)
      (localUniformizerIntPow v s • 1) (localIntegerCartanDiagonal v q)) 1 X)
    rw [quadricVectorTransform_mul,quadricVectorTransform_mul,mul_one,←mul_assoc W]
    exact hi
  have he := low_cartan_scalar v s q hq (low_cartan_det v s q U W X hU hW hX hd) b hb hdiag
  refine ⟨_,localUniformizerIntPow_ne_zero v (q 0),W*X,localGL_mul v hW hX,?_⟩
  rw [he,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]

end SelmerRank.HigherRecord
